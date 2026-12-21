module

public import Response.SAT.GSimple
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Frame
open ER (Law UnitInterval)
open Reflection (State)
variable {g : ℝ → ℝ} {c : ℝ} {s : State}

theorem Profile.gauge (hg : Profile g) : Gauge (polar g) :=
  polar_gauge fun x hx => (hg.bound x hx).1

theorem Profile.each (hg : Profile g) (hc : 0 ≤ c) (h : Live s)
    (j : Domain) (o : Bool) (Z : UnitInterval) :
    0 ≤ splitRate c g j o s Z := by
  rw [← split_rate c g j o h Z]
  exact rate_nn hc hg.gauge _ _

theorem Profile.cost (hg : Profile g) (hc : 0 ≤ c) (h : Live s)
    (j : Domain) (Z : UnitInterval) :
    ‖simple c g j s Z‖ ≤ 3*c*reciprocal s.2.1 := by
  have hh := (add_nonneg (hg.each hc h j true Z)
    (hg.each hc h j false Z)).trans (hg.both hc h j Z)
  rw [Real.norm_of_nonneg hh]
  have hq := hg.side_mem true h j Z
  have hp := hg.side_mem false h j Z
  have hu := (hg.bound _ j.2.property).1
  have he := prior_mem j Z
  have ha := s.1.1.property.1
  have hb := sub_nonneg.mpr s.2.1.property.2
  have hd : s.2.1.val ≤ base s.1.1.val s.2.1.val (1-v j*Z.val) :=
    le_add_of_nonneg_right (mul_nonneg (mul_nonneg ha hb) he.1.le)
  have hz := Z.property.1
  have hl := h.2
  have hm := hl.trans_le hd
  have hn := zero_lt_one.trans_le hu
  have hx : √(s.1.2.val*s.2.2.val) ≤ 1 := sqrt_le_one.mpr
    ((mul_le_of_le_one_left s.2.2.property.1 s.1.2.property.2).trans s.2.2.property.2)
  have hy : 1-√s.2.2.val ≤ 1 := sub_le_self _ (sqrt_nonneg _)
  let q := g (side true s.1.1.val s.2.1.val (1-v j*Z.val))
  let p := g (side false s.1.1.val s.2.1.val (1-v j*Z.val))
  have hw : max (p-q) 0 ≤ 0.9 := max_le (by unfold p q; linarith [hp.2,hq.1]) (by norm_num)
  have hs : q+1.073*(1-√s.2.2.val)*max (p-q) 0 ≤ 3 := by
    have := mul_le_mul (mul_le_mul_of_nonneg_left hy
      (show (0:ℝ) ≤ 1.073 by norm_num)) hw (le_max_right _ _) (by norm_num)
    have hq' : q ≤ 1.9 := hq.2
    linarith
  have hfac : 0 ≤ c*Z.val/g (v j)/base s.1.1.val s.2.1.val (1-v j*Z.val) :=
    div_nonneg (div_nonneg (mul_nonneg hc hz) hn.le) hm.le
  simp only [simple,reciprocal]
  apply le_trans (mul_le_mul_of_nonneg_left hs (mul_nonneg hfac (sqrt_nonneg _)))
  rw [mul_comm _ (3:ℝ),mul_assoc,← div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right hfac hx).trans ?_)
    (by norm_num)
  exact div_le_div₀ hc ((div_le_self (by positivity) hu).trans
    (mul_le_of_le_one_right hc Z.property.2)) hl hd

theorem Profile.meas_side (hg : Profile g) (o : Bool) (j : Domain) :
    Measurable (fun z : State × UnitInterval =>
      g (side o z.1.1.1.val z.1.2.1.val (1-v j*z.2.val))) := by
  apply hg.meas.comp
  cases o <;> simp only [side,slope,right,left,Green.model,Green.Coeff.eval,Green.plane,
    ite_true,Bool.false_eq_true,ite_false] <;> fun_prop

theorem Profile.meas_rate (hg : Profile g) (c : ℝ) (j : Domain) (o : Bool) :
    Measurable (fun z : State × UnitInterval => splitRate c g j o z.1 z.2) := by
  have hbase : Measurable (fun z : State × UnitInterval =>
      c*z.2.val/g (v j)/base z.1.1.1.val z.1.2.1.val (1-v j*z.2.val)) := by
    unfold base
    fun_prop
  have htax : Measurable (fun z : State × UnitInterval =>
      tax (Green.model o z.1.1.2.val z.1.2.2.val) (u j)) := by
    cases o <;> simp only [tax,det,slope,left,right,Green.model,Green.Coeff.eval,
      Green.plane,ite_true,Bool.false_eq_true,ite_false] <;> fun_prop
  exact (hbase.mul htax).mul (hg.meas_side o j)

theorem Profile.meas_simple (hg : Profile g) (c : ℝ) (j : Domain) :
    Measurable (fun z : State × UnitInterval => simple c g j z.1 z.2) := by
  have ht := hg.meas_side true j
  have hf := hg.meas_side false j
  have hbase : Measurable (fun z : State × UnitInterval =>
      c*z.2.val/g (v j)/base z.1.1.1.val z.1.2.1.val (1-v j*z.2.val) *
        √(z.1.1.2.val*z.1.2.2.val)) := by
    unfold base
    fun_prop
  have hs : Measurable (fun z : State × UnitInterval => (1.073 : ℝ)*(1-√z.1.2.2.val)) := by
    fun_prop
  exact hbase.mul (ht.add (hs.mul ((hf.sub ht).max measurable_const)))
end Response.SAT.Frame