module

public import SATEnergyOrdinaryCensusCost
public import SATEnergyOrdinarySignedCutoff
@[expose] public section

/-! A high-degree split has an entropy price supported on just the two signed
singleton cells. The coefficient of the vanishing tail is independent of the cutoff. -/

noncomputable section
open scoped Classical BigOperators
open Finset
namespace Response.SATModel.CensusReturn

variable {T : Type} [Fintype T]

private theorem one_profile_tail_bound (e : T ↪ (Bool → ℕ)) (p : T → ℝ)
    (b : Bool) {δ q : ℝ} (hδ : 0 ≤ δ) (hq : 0 < q)
    (h : ∀ a, e a = singletonSign b → p a = q) :
    (∑ a : T, if e a = singletonSign b then δ / p a else 0) ≤ δ / q := by
  by_cases hb : ∃ a : T, e a = singletonSign b
  · obtain ⟨a, ha⟩ := hb
    rw [Finset.sum_eq_single a]
    · rw [ite_eq_left ha, h a ha]
    · intro j _ hj
      exact ite_eq_right (fun hja => hj (e.injective (hja.trans ha.symm)))
    · simp
  · simp only [not_exists] at hb
    simp [hb, div_nonneg hδ hq.le]

/-- Rounding errors are paid at fixed cutoff; the discarded tail itself is
charged only against the two singleton reference masses. -/
theorem censusCost_le_signed_singleton_tail
    (e : T ↪ (Bool → ℕ)) (k : T → ℕ) (p err : T → ℝ) {n : ℕ}
    (hk : ∑ a, k a = n) (hn : 0 < n) (hp : ∀ a, 0 < p a)
    (he : ∀ a, 0 ≤ err a) {δ q : ℝ} (hδ : 0 ≤ δ) (hq : 0 < q)
    (hs : ∀ a b, e a = singletonSign b → p a = q)
    (hh : ∀ a, (k a : ℝ) / n ≤ p a +
      (if ∃ b, e a = singletonSign b then δ else 0) + err a) :
    censusCost k p ≤ (n : ℝ) * (2 * (δ / q) + ∑ a, err a / p a) := by
  let gain : T → ℝ := fun a =>
    (if ∃ b, e a = singletonSign b then δ else 0) + err a
  have hg (a : T) : 0 ≤ gain a := by
    unfold gain
    apply add_nonneg _ (he a)
    split
    · exact hδ
    · exact le_rfl
  have hi (a : T) : (k a : ℝ) / n ≤ p a + gain a := by
    simpa only [gain, add_assoc] using hh a
  refine (censusCost_le_positive_excess k p gain hk hn hp hg hi).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  have hterm (a : T) :
      gain a / p a ≤ (if e a = singletonSign false then δ / p a else 0)
        + (if e a = singletonSign true then δ / p a else 0) + err a / p a := by
    have hpos : 0 ≤ δ / p a := div_nonneg hδ (hp a).le
    unfold gain
    rw [add_div]
    by_cases h₀ : e a = singletonSign false <;> by_cases h₁ : e a = singletonSign true
    · simp only [ite_eq_left h₀, ite_eq_left h₁, ite_eq_left (show ∃ b, e a = singletonSign b from ⟨false,h₀⟩)]
      linarith
    · simp only [ite_eq_left h₀, ite_eq_right h₁,
        ite_eq_left (show ∃ b, e a = singletonSign b from ⟨false,h₀⟩), add_zero, le_rfl]
    · simp only [ite_eq_right h₀, ite_eq_left h₁,
        ite_eq_left (show ∃ b, e a = singletonSign b from ⟨true,h₁⟩), zero_add, le_rfl]
    · have hh' : ¬ ∃ b, e a = singletonSign b := by
        rintro ⟨b,hb⟩
        cases b
        · exact h₀ hb
        · exact h₁ hb
      simp [h₀,h₁,hh']
  refine (Finset.sum_le_sum (fun a _ => hterm a)).trans ?_
  simp only [Finset.sum_add_distrib]
  have hf := one_profile_tail_bound e p false hδ hq (fun a => hs a false)
  have ht := one_profile_tail_bound e p true hδ hq (fun a => hs a true)
  linarith

end Response.SATModel.CensusReturn

#print axioms Response.SATModel.CensusReturn.censusCost_le_signed_singleton_tail
