module

public import Response.Regular.TransferDeriv
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C]

theorem sum_jump (β : ℝ) (f : Option C → ℝ) (a b : Option C) :
    ∑ u, f u * transferLetter β a u b = f a + f none * (β * jumpOrder a b) := by
  simp [transferLetter,mul_add,Finset.sum_add_distrib]

theorem split_transfer (β : ℝ) (μ : Labels C → ℝ) (v : Labels C → Labels C → ℝ)
    (zero : ∀ u, ∑ b, v u b = 0) (a : Labels C) :
    transferRow β μ v a =
      β * μ (none,a.2) * (∑ b, v (none,a.2) b * jumpOrder a.1 b.1) +
      β * μ (a.1,none) * (∑ b, v (a.1,none) b * jumpOrder a.2 b.2) +
      β^2 * μ (none,none) * (∑ b, v (none,none) b * jumpOrder a.1 b.1 * jumpOrder a.2 b.2) := by
  have h (b : Labels C) :
      (∑ u, μ u * (v u b * transferPair β a u b)) =
      v a b * μ a + β * μ (none,a.2) * (v (none,a.2) b * jumpOrder a.1 b.1) +
      β * μ (a.1,none) * (v (a.1,none) b * jumpOrder a.2 b.2) +
      β^2 * μ (none,none) * (v (none,none) b * jumpOrder a.1 b.1 * jumpOrder a.2 b.2) := by
    rw [Fintype.sum_prod_type]
    have m (u : Option C) :
        (∑ j, μ (u,j) * (v (u,j) b * transferPair β a (u,j) b)) =
        (μ (u,a.2) * v (u,a.2) b + μ (u,none) * v (u,none) b * (β * jumpOrder a.2 b.2)) *
        transferLetter β a.1 u b.1 := by
      rw [← sum_jump β (fun j => μ (u,j) * v (u,j) b) a.2 b.2,Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold transferPair
      ring
    simp_rw [m]
    rw [sum_jump]
    cases a
    ring
  unfold transferRow
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [h]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,zero,
    zero_mul,zero_add]

end Response.Regular
