module

public import Response.SAT.GBox
public import Response.SATModel.Boundary
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Frame
open ER (Law UnitInterval)
open SATModel.Field (Rates)
open SATModel.Boundary (rate_mem in_box rate_pos)
variable {ρ : Law} {ν : ChannelLaw} {d D : ℝ}

def coeffNum (i : ℕ) : ℕ := 48806*0^i + 6759*20^i + 15818*54^i + 28277*56^i + 340*99^i

theorem coeff_exact (i : ℕ) : coeff i = (coeffNum i:ℝ)/(100000*100^i) := by
  unfold coeff blend coeffNum
  push_cast
  conv_lhs => rw [show (0:ℝ) = 0/100 by norm_num]
  rw [
      show (0.2:ℝ) = 20/100 by norm_num, show (0.54:ℝ) = 54/100 by norm_num,
      show (0.56:ℝ) = 56/100 by norm_num, show (0.99:ℝ) = 99/100 by norm_num]
  simp only [div_pow]
  ring

def cents (i : ℕ) : ℕ :=
  (coeffNum i * 99^i * capDen i) / (10 * capNum i * 10000^i)

theorem cents_le (i : ℕ) (hi : i < 400) :
    (cents i:ℝ) ≤ 10000 * (coeff i / exactCap i * (0.99:ℝ)^i) := by
  obtain ⟨_,_,hn,hd⟩ := cap_positions ⟨i,hi⟩
  have hw : (cents i:ℝ) * (10 * capNum i * 10000^i) ≤
      (coeffNum i:ℝ) * 99^i * capDen i := by
    exact_mod_cast Nat.div_mul_le_self (coeffNum i * 99^i * capDen i) (10 * capNum i * 10000^i)
  rw [coeff_exact,exactCap,show (0.99:ℝ) = 99/100 by norm_num,div_pow]
  have hn' : (0:ℝ) < capNum i := Nat.cast_pos.mpr hn
  have hd' : (0:ℝ) < capDen i := Nat.cast_pos.mpr hd
  rw [show (10000:ℝ) = 100^2 by norm_num, pow_right_comm] at hw
  field_simp
  linarith only [hw]

def accumulated : ℕ → ℕ
  | 0 => 0
  | i+1 => accumulated i + cents i

set_option maxHeartbeats 6000000 in
theorem accumulated_checked : 295000 ≤ accumulated 400 := by
  decide +kernel

theorem accumulated_le (y : ℝ) (hy : 0.99 ≤ y) (k : ℕ) (hk : k ≤ 400) :
    (accumulated k:ℝ) ≤ 10000 * poly exactCap k y := by
  induction k with
  | zero => simp [accumulated,poly]
  | succ k ih =>
    rw [accumulated,Nat.cast_add,poly,Finset.sum_range_succ,mul_add]
    refine add_le_add (ih (by omega)) ((cents_le k hk).trans ?_)
    gcongr
    · exact div_nonneg (coeff_nn k) (cap_pos k hk).le

theorem tail_bound (hd : d ≤ 6.40018) (hD : D ≤ 0.01) :
    2*d*(1.97*2.25) ≤ 1.954*poly exactCap 400 (1-D) := by
  have hc : (295000:ℝ) ≤ accumulated 400 := by exact_mod_cast accumulated_checked
  linarith only [hd,hc,accumulated_le (1-D) (by linarith) 400 le_rfl]

theorem dust_bound (hd : 0 ≤ d) (hk : kappa d ν ≤ 0.74) :
    exp (kappa d ν / 2)-1 ∈ Set.Icc (0:ℝ) 0.44774 := by
  constructor
  · apply sub_nonneg.mpr
    exact Real.one_le_exp_iff.mpr (div_nonneg
      (mul_nonneg (by positivity) (integral_nonneg dust_nn)) (by norm_num))
  have hh := Real.exp_bound' (by norm_num : (0:ℝ) ≤ 0.37)
    (by norm_num : (0.37:ℝ) ≤ 1) (show 0 < 9 by decide)
  have hu := Real.exp_le_exp.mpr (show kappa d ν / 2 ≤ 0.37 by linarith only [hk])
  norm_num [Finset.sum_range_succ, Nat.factorial] at hh
  linarith only [hh, hu]

/-- The one *scalar* comparison left on the moving side. No posterior
law occurs in this gate. Scales are positive; their infimum can be zero. -/
def MovingGrid (d : ℝ) (ρ : Law) :=
  ∀ D ∈ Set.Ioc (0.01:ℝ) 1,
    let F := fun i => panelCost (armPrior d ρ).toMeasure (splitFee D i)
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧
      (∀ r : UnitInterval, 0 < r.val → F false (r,fullValue) + F true (fullValue,r) ≤ x) ∧
      (∀ z : Input, 0 < z.1.val → 0 < z.2.val → F true z ≤ y) ∧
      12.80036*(F false (fullValue,fullValue) + (0.44774*x + 0.44774^2*y)) ≤
        1.954*poly exactCap 400 (1-D)

theorem MovingGrid.rows (hg : MovingGrid d ρ) (hd : d ∈ Rates) (hk : kappa d ν ≤ 0.74) :
    ArmRows ρ d ν (poly exactCap 400) := by
  have h0 : 0 ≤ d := (by norm_num [SATModel.Field.lo,SATModel.Field.lower] :
    0 ≤ SATModel.Field.lo).trans hd.1
  have h1 : d ≤ 6.40018 := hd.2.trans (by norm_num [SATModel.Field.hi,SATModel.Field.upper])
  intro D hD
  rcases le_or_gt D 0.01 with h|h
  · exact Or.inl (tail_bound h1 h)
  obtain ⟨x,y,hx,hy,hfx,hfy,hr⟩ := hg D ⟨h,hD.2⟩
  refine Or.inr ⟨x,y,hfx,hfy,?_⟩
  have ht := dust_bound h0 hk
  have ht' := ht.1
  let a := panelCost (armPrior d ρ).toMeasure (splitFee D false) (fullValue,fullValue)
  have hm : a + ((exp (kappa d ν / 2)-1)*x + (exp (kappa d ν / 2)-1)^2*y) ≤
      a + (0.44774*x + 0.44774^2*y) := by
    have htu := ht.2
    gcongr
  refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*d)).trans ?_
  rcases le_total 0 (a + (0.44774*x + 0.44774^2*y)) with ha|ha
  · exact (mul_le_mul_of_nonneg_right (by linarith only [h1] : 2*d ≤ 12.80036) ha).trans hr
  · apply (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2*d) ha).trans
    apply mul_nonneg (by norm_num)
    exact Finset.sum_nonneg fun i hi => mul_nonneg
      (div_nonneg (coeff_nn i) (cap_pos i (Finset.mem_range.mp hi)).le)
      (pow_nonneg (sub_nonneg.mpr hD.2) i)

/-- Use the actual chosen zero. Both remaining tests concern *only* the
scalar prior; the bound applies uniformly to all calibrated disclosures
with kappa at most 0.74. -/
theorem priced_chosen (ht : Green.Tested SATModel.Boundary.rate SATModel.Boundary.prior) (hg : MovingGrid SATModel.Boundary.rate SATModel.Boundary.prior)
    (hn : Calibrated SATModel.Boundary.prior ν) (hk : kappa SATModel.Boundary.rate ν ≤ 0.74) :
    Reflection.Prices SATModel.Boundary.rate (End.full SATModel.Boundary.prior) ν :=
  priced_box rate_pos.le in_box SATModel.Boundary.stationary hn ht (hg.rows rate_mem hk)

end Response.SAT.Frame
#print axioms Response.SAT.Frame.accumulated_checked
#print axioms Response.SAT.Frame.tail_bound
#print axioms Response.SAT.Frame.dust_bound
#print axioms Response.SAT.Frame.MovingGrid.rows
#print axioms Response.SAT.Frame.priced_chosen
