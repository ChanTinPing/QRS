module

public import Response.QRS.Records
@[expose] public section
open NNReal Finset
noncomputable section
namespace Response.QRS
variable {B X : Type} [Fintype B] [Fintype X]

theorem sum_ratio (f : X → ℝ≥0) (c : ℝ≥0) :
    (∑ x, f x/c) = (∑ x, f x)/c := by
  simp only [div_eq_mul_inv,sum_mul]

theorem post_sum {y : B → ℝ≥0} (h : massTotal y ≠ 0) : ∑ b, normalizeMass y b = 1 := by
  unfold normalizeMass
  rw [sum_ratio]
  exact div_self h

def weights (w : X → ℝ≥0) (y : X → B → ℝ≥0) (q : B → ℝ≥0) (x : X) :=
  w x * massTotal (y x) / massTotal q

theorem mass_mix (w : X → ℝ≥0) (y : X → B → ℝ≥0) :
    massTotal (∑ x, w x • y x) = ∑ x, w x * massTotal (y x) := by
  simp only [massTotal,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_comm

/-- After selecting the output, the fine posterior averages to the coarse
posterior under the selected branch probabilities, including zero branches. -/
theorem calibrated {w : X → ℝ≥0} {y : X → B → ℝ≥0} {q : B → ℝ≥0}
    (h : q = ∑ x, w x • y x) (hq : massTotal q ≠ 0) :
    (∑ x, weights w y q x) = 1 ∧
    ∀ b, (∑ x, weights w y q x * normalizeMass (y x) b) = normalizeMass q b := by
  constructor
  · unfold weights
    rw [sum_ratio,← mass_mix,h]
    exact div_self (h ▸ hq)
  intro b
  simp only [weights,div_mul_eq_mul_div,mul_assoc,normalized_weighted,sum_ratio]
  unfold normalizeMass
  simp only [h,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
end Response.QRS
#print axioms Response.QRS.calibrated
