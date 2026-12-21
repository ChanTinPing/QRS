module

public import Response.Regular.ExpPinTail
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

variable {C D : Type*} [DecidableEq C] [Fintype D]

theorem event_mass (π : D → C) (p : D → ℝ) (I : Finset C) :
    (∑ i ∈ I, ∑ a, if π a = i then p a else 0) =
      ∑ a, if π a ∈ I then p a else 0 := by
  rw [Finset.sum_comm]
  simp

theorem pair_mass (π σ : D → C) (p : D → ℝ) (I J : Finset C) :
    (∑ i ∈ I, ∑ j ∈ J, ∑ a, if π a = i ∧ σ a = j then p a else 0) =
      ∑ a, if π a ∈ I ∧ σ a ∈ J then p a else 0 := by
  simp_rw [ite_and]
  simp_rw [Finset.sum_comm (t := Finset.univ)]
  simp

theorem two_mass_lower (π σ : D → C) (p : D → ℝ) (norm : ∑ a, p a = 1)
    (I J : Finset C) {b h : ℝ}
    (lm : ∀ i ∈ I, b ≤ ∑ a, if π a = i then p a else 0)
    (ln : ∀ i ∈ J, b ≤ ∑ a, if σ a = i then p a else 0)
    (cap : ∀ i ∈ I, ∀ j ∈ J, (∑ a, if π a = i ∧ σ a = j then p a else 0) ≤ h) :
    ((I.card+J.card:ℕ):ℝ) * b - (I.card:ℝ)*J.card*h ≤ 1 - avoidPair π σ p I J := by
  have l := Finset.sum_le_sum lm
  have r := Finset.sum_le_sum ln
  have c := Finset.sum_le_sum fun i hi => Finset.sum_le_sum (cap i hi)
  rw [Finset.sum_const,nsmul_eq_mul,event_mass] at l r
  simp only [Finset.sum_const,nsmul_eq_mul,pair_mass] at c
  have eq : 1 - avoidPair π σ p I J =
      (∑ a, if π a ∈ I then p a else 0) + (∑ a, if σ a ∈ J then p a else 0) -
      ∑ a, if π a ∈ I ∧ σ a ∈ J then p a else 0 := by
    unfold avoidPair
    rw [← norm, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases u : π i ∈ I <;> by_cases v : σ i ∈ J <;> simp [u,v]
  rw [eq,Nat.cast_add]
  linarith only [l,r,c]

end Response.Regular
