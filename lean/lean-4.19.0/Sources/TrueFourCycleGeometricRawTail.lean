module

public import TrueFourCyclePaidChainMeasure
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
@[expose] public section

/-! Numerical raw cutoff at a linear multiple of the replica degree;
used only for the exceptional long-history sector before private
lifetime calibrations. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival MeasureTheory
open scoped ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

private theorem exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h := Real.exp_bound' (x:=(1:ℝ)) (n:=3) (by norm_num) le_rfl (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial_succ] at h
  linarith

theorem raw_factorial_tail_le_geometric (B d : ℕ) (h : 6*B ≤ d) :
    (B : ℝ)^d / (d.factorial : ℝ) ≤ (1/2 : ℝ)^d := by
  have hD : (0 : ℝ) ≤ d := by positivity
  have hF : (0 : ℝ) < d.factorial := by positivity
  have hR : (B : ℝ) ≤ (d : ℝ)/6 := by
    have h' : (6 : ℝ)*(B : ℝ) ≤ (d : ℝ) := by exact_mod_cast h
    linarith
  calc
    _ ≤ ((d : ℝ)/6)^d / (d.factorial : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hR _) hF.le
    _ = ((d : ℝ)^d / (d.factorial : ℝ)) / (6:ℝ)^d := by rw [div_pow]; ring
    _ ≤ Real.exp (d : ℝ) / (6:ℝ)^d :=
      div_le_div_of_nonneg_right (Real.pow_div_factorial_le_exp _ hD _) (by positivity)
    _ = (Real.exp 1)^d / (6:ℝ)^d := by rw [← Real.exp_natCast_mul, mul_one]
    _ ≤ (3:ℝ)^d / (6:ℝ)^d := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Real.exp_pos _).le exp_one_le_three _) (by positivity)
    _ = _ := by rw [← div_pow]; norm_num

theorem replicaLongWalk_mass_geometric {d : ℕ} {S : Finset Offer} (label : Fin d ≃ S)
    {Q : Type*} [Fintype Q] [Nonempty Q] (B l : ℕ) (hB : 0 < B) (hl : 0 < l)
    (h : ∀ e : Edge, (incidence S e).card ≤ B)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hLen : 6*(Fintype.card Q * (3*B)) ≤ l) :
    PriorityClockLaw.clockMeasure μ {x : Fin d × Q → ℝ | replicaLongWalk label l x} ≤
      ((d * Fintype.card Q : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (1/2))^l := by
  refine (replicaLongWalk_mass label B l hB hl h μ).trans ?_
  have hR := ENNReal.ofReal_le_ofReal
    (raw_factorial_tail_le_geometric (Fintype.card Q * (3*B)) l hLen)
  have hp : (0 : ℝ) < l.factorial := by positivity
  rw [ENNReal.ofReal_div_of_pos hp,ENNReal.ofReal_pow (by positivity : 0 ≤ (↑(Fintype.card Q * (3*B)) : ℝ)),
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1/2)] at hR
  simp only [ENNReal.ofReal_natCast,div_eq_mul_inv] at hR
  simp only [one_mul] at hR
  push_cast at hR ⊢
  rw [mul_assoc]
  simpa only [one_div] using mul_le_mul_right hR ((d : ℝ≥0∞) * (Fintype.card Q : ℝ≥0∞))

end
end JSP960.TrueFourCycle

