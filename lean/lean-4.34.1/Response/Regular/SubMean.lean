module

public import Response.Regular.WeightedSelections
@[expose] public section

noncomputable section
namespace Response.Regular
variable {A B : Type*} {S : Finset A} {T : Finset B} {y : ℝ}

def subMean (S : Finset A) (T : Finset B) (y : ℝ) (f : Finset A → Finset B → ℝ) :=
  ∑ I ∈ S.powerset, ∑ J ∈ T.powerset, y^(I.card+J.card) * f I J

theorem subMean_add (f g : Finset A → Finset B → ℝ) :
    subMean S T y (fun I J => f I J + g I J) = subMean S T y f + subMean S T y g := by
  simp only [subMean,mul_add,Finset.sum_add_distrib]

theorem subMean_mul (a : ℝ) (f : Finset A → Finset B → ℝ) :
    subMean S T y (fun I J => a*f I J) = a * subMean S T y f := by
  simp only [subMean,Finset.mul_sum,mul_left_comm a]

theorem subMean_mono (hy : 0 ≤ y) {f g : Finset A → Finset B → ℝ}
    (le : ∀ I ⊆ S, ∀ J ⊆ T, f I J ≤ g I J) :
    subMean S T y f ≤ subMean S T y g := by
  exact Finset.sum_le_sum fun I hi => Finset.sum_le_sum fun J hj =>
    mul_le_mul_of_nonneg_left (le I (Finset.mem_powerset.mp hi) J (Finset.mem_powerset.mp hj))
      (pow_nonneg hy _)

theorem subMean_swap (f : Finset A → Finset B → ℝ) :
    subMean S T y f = subMean T S y (fun J I => f I J) := by
  unfold subMean
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun I _ => by rw [Nat.add_comm]

def subMass (S : Finset A) (T : Finset B) (y : ℝ) := (1+y)^S.card * (1+y)^T.card

theorem row_weight [DecidableEq A] (S : Finset A) (T : Finset B) (hy : 0 ≤ y)
    (f : A → ℝ) (hf : ∀ i, 0 ≤ f i) :
    subMean S T y (fun I _ => ∑ i ∈ I, f i) ≤ subMass S T y * (y * ∑ i ∈ S, f i) := by
  have e (I : Finset A) :
      (∑ J ∈ T.powerset, y^(I.card+J.card)*(∑ i ∈ I, f i)) =
      (1+y)^T.card * (y^I.card * ∑ i ∈ I, f i) := by
    simp only [pow_add,← Finset.sum_mul,← Finset.mul_sum,subset_poly]
    ring
  unfold subMean subMass
  simp_rw [e]
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (weighted_incidences S hy f hf)
    (pow_nonneg (by linarith : 0 ≤ 1+y) T.card)).trans_eq (by ring)

theorem col_weight [DecidableEq B] (S : Finset A) (T : Finset B) (hy : 0 ≤ y)
    (f : B → ℝ) (hf : ∀ i, 0 ≤ f i) :
    subMean S T y (fun _ J => ∑ j ∈ J, f j) ≤ subMass S T y * (y * ∑ j ∈ T, f j) := by
  rw [subMean_swap]
  exact (row_weight T S hy f hf).trans_eq (by unfold subMass; ring)

end Response.Regular
