module

public import Response.SATModel.Rebate
public import Response.SATModel.LogSeries
@[expose] public section

/-!
# Readout against an atom

The real logarithm in a marked column has the ordinary scalar response
as its coefficients, with the factor 1/j from the chosen inner product.
An unmarked value is the same scalar update as in the threshold theorem.
-/

noncomputable section
namespace Response.SATModel.Field
open MeasureTheory Real Finset
open ER (Law UnitInterval)
open SAT (Input independent)

def updateLaw (A : Law) : Law :=
  ⟨(independent A A).map (Function.uncurry SAT.report), by
    constructor
    rw [Measure.map_apply SAT.report_meas MeasurableSet.univ]
    simp⟩

def read (μ : Measure Input) (g : Input → Input) (j : ℕ) :=
  ∫ u, (SAT.report (g u).1 (g u).2).val^j ∂μ

theorem read_update (A : Law) (j : ℕ) :
    read (independent A A) id j = moment (updateLaw A) j := by
  have hh : Continuous (fun x : UnitInterval => x.val^j) := continuous_subtypeVal.pow _
  unfold moment updateLaw
  change _ = ∫ x, x.val^j ∂(independent A A).map (Function.uncurry SAT.report)
  rw [integral_map SAT.report_meas.aemeasurable hh.aestronglyMeasurable]
  rfl

theorem update_warning (d : ℝ) (P : Law) : updateLaw (arm d (warning P)) = SAT.scalar d P := by
  rw [arm_warning]
  rfl

def slope (μ : Measure Input) (s : UnitInterval) (j : ℕ) :=
  read μ (left s) j + read μ (right s) j - 2 * read μ id j

variable {μ : Measure Input} [IsFiniteMeasure μ] {s t : UnitInterval}

theorem obs_series (ht : 0 < t.val) {g : Input → Input} (hg : Measurable g) :
    HasSum (fun n : ℕ => (1-t.val)^(n+1) * read μ g (n+1) / ((n:ℝ)+1))
      (∫ u, obs t (g u) ∂μ) := by
  have hm : Measurable (fun x => (SAT.report (g x).1 (g x).2).val) :=
    measurable_subtypeVal.comp (SAT.report_meas.comp hg)
  have hi := Upper.log_series (μ := μ) (g := fun _ => t.val) (f := fun u =>
      (1-t.val) * (SAT.report (g u).1 (g u).2).val)
    (measurable_const.mul hm) (integrable_const _) (Filter.Eventually.of_forall fun u =>
      ⟨ht,mul_nonneg (sub_nonneg.mpr t.property.2)
        (SAT.report (g u).1 (g u).2).property.1, obs_gap t (g u)⟩)
  apply hi.2.congr_fun
  intro n
  simp only [mul_pow,read,integral_const_mul]

theorem entry_series (d : ℝ) (P : Law) (s : UnitInterval) (ht : 0 < t.val) :
    HasSum (fun n : ℕ => (1-t.val)^(n+1) * slope (fullField d P) s (n+1) / ((n:ℝ)+1))
      (entry d P s t) := by
  let ν := fullField d P
  have hl : Measurable (left s) := by unfold left SAT.mult; fun_prop
  have hr : Measurable (right s) := by unfold right SAT.mult; fun_prop
  have h1 := obs_int (μ := ν) ht hl
  have h2 := obs_int (μ := ν) ht hr
  have h3 : Integrable (obs t) ν := obs_int ht measurable_id
  have h12 : Integrable (fun u => obs t (left s u) + obs t (right s u)) ν := h1.add h2
  unfold entry changeObs
  rw [integral_sub h12 (h3.const_mul 2),integral_add h1 h2,integral_const_mul]
  apply (((obs_series (μ := ν) ht hl).add (obs_series ht hr)).sub
    ((obs_series (μ := ν) ht measurable_id).mul_left 2)).congr_fun
  intro n
  dsimp only [slope,ν]
  ring


variable {ι : Type} [Fintype ι]

def hit (v : ι → ℝ) (s : ι → UnitInterval) (j : ℕ) := ∑ i, v i * (1 - (s i).val)^j

theorem hit_series (v : ι → ℝ) {a : ι → UnitInterval} (ha : ∀ i, 0 < (a i).val) :
    HasSum (fun n : ℕ => hit v a (n+1)^2 / ((n:ℝ)+1)) (bill hitCost v a) := by
  have hh (i j : ι) : |(1 - (a i).val)*(1-(a j).val)| < 1 := by
    have hi := sub_nonneg.mpr (a i).property.2
    have hj := sub_nonneg.mpr (a j).property.2
    rw [abs_of_nonneg (mul_nonneg hi hj)]
    exact (mul_le_of_le_one_right hi (sub_le_self _ (a j).property.1)).trans_lt
      (sub_lt_self _ (ha i))
  have h := hasSum_sum (s := univ) fun i _ => hasSum_sum (s := univ)
    fun j _ => (hasSum_pow_div_log_of_abs_lt_one (hh i j)).mul_left (v i * v j)
  apply h.congr_fun
  intro n
  rw [hit,sq,sum_mul_sum]
  simp only [sum_div]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [mul_pow]
  ring

theorem column_series (d : ℝ) (P : Law) (p : UnitInterval)
    (v : ι → ℝ) {a : ι → UnitInterval} (ha : ∀ i, 0 < (a i).val) :
    HasSum (fun n : ℕ =>
      hit v a (n+1) * slope (fullField d P) p (n+1) / ((n:ℝ)+1))
      (∑ i, v i * entry d P p (a i)) := by
  apply (hasSum_sum (s := univ) fun i _ =>
    (entry_series d P p (ha i)).mul_left (v i)).congr_fun
  intro n
  simp only [hit,sum_mul,sum_div]
  apply sum_congr rfl
  intro i _
  ring

theorem entry_bound {d : ℝ} {P : Law} (hp : ∀ᵐ z ∂P.toMeasure, 0 < z.val) (hd : 0 ≤ d)
    (v : ι → ℝ) {a : ι → UnitInterval} (ha : ∀ i, 0 < (a i).val) :
    bill (entry d P) v a ≤ bill hitCost v a := by
  have hx : ∀ i, Pos (tests a i) := fun i => axes_pos (ha i.1) i.2
  have h := (averaged (signed_zero v) hx (half_pos hp d)).2
  have he (u w : Input) : cross (signed v) (tests a) u w =
      2 * quad v (fun i j => response u w (a i) (a j)) :=
    stencil_quad v a (fun p q => cost 1 (step u p) (step w q))
  simp only [he,integral_const_mul,energy,stencil_quad,stencil_one,full_quad hp hd v ha] at h
  exact (mul_le_mul_iff_right₀ (show (0:ℝ)<2 by norm_num)).mp h

#print axioms entry_series
#print axioms hit_series
#print axioms entry_bound
end Response.SATModel.Field
