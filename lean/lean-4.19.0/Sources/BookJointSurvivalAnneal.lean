module

public import BookJointSurvivalLedger
@[expose] public section

/-!
The genuine prefix is charged exactly once when paying for a required
underlying support and a conditional suffix witness.
-/

namespace JSP960.BookJointSurvival
open JSP960.CodegreeMomentAssembly
open scoped BigOperators

/-- Keep the prefix and the complete genuine continuation outcome.
The conditional law may be different for every prefix. -/
def compoundLaw {H : Type*} {W : H → Type*}
    (prefixLaw : OutcomeLaw H) (suffixLaw : (h : H) → OutcomeLaw (W h)) :
    OutcomeLaw (Σ h, W h) where
  outcomes := prefixLaw.outcomes.sigma (fun h => (suffixLaw h).outcomes)
  weight := fun x => prefixLaw.weight x.1 * (suffixLaw x.1).weight x.2
  weight_nonneg := by
    intro x hx
    obtain ⟨ha,hb⟩ := Finset.mem_sigma.mp hx
    exact mul_nonneg (prefixLaw.weight_nonneg _ ha) ((suffixLaw x.1).weight_nonneg _ hb)
  total := by
    rw [Finset.sum_sigma]
    simp_rw [← Finset.mul_sum,(suffixLaw _).total,mul_one]
    exact prefixLaw.total

theorem compound_probability {H : Type*} {W : H → Type*}
    (prefixLaw : OutcomeLaw H) (suffixLaw : (h : H) → OutcomeLaw (W h))
    (P : (h : H) → W h → Bool) :
    prob (compoundLaw prefixLaw suffixLaw) (fun x => P x.1 x.2) =
      ∑ h ∈ prefixLaw.outcomes, prefixLaw.weight h * prob (suffixLaw h) (P h) := by
  unfold prob compoundLaw
  rw [Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  ring

/-- The prefix gate can contain stopped spread/tracking and all of a
certificate's present edges. The probability price is not paid on the
bad prefix at all. -/
theorem anneal_with_prefix_support {H : Type*} {W : H → Type*}
    (prefixLaw : OutcomeLaw H) (suffixLaw : (h : H) → OutcomeLaw (W h))
    (prefixOK : H → Bool) (P : (h : H) → W h → Bool)
    {U : ℝ}
    (hSupport : ∀ h ∈ prefixLaw.outcomes, ∀ w ∈ (suffixLaw h).outcomes,
      P h w = true → prefixOK h = true)
    (hCond : ∀ h ∈ prefixLaw.outcomes, prefixOK h = true → prob (suffixLaw h) (P h) ≤ U) :
    prob (compoundLaw prefixLaw suffixLaw) (fun x => P x.1 x.2) ≤ prob prefixLaw prefixOK * U := by
  rw [compound_probability]
  unfold prob
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun h hh => ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (prefixLaw.weight_nonneg h hh)
  change prob (suffixLaw h) (P h) ≤ bit (prefixOK h)*U
  cases hp : prefixOK h
  · have hZero : prob (suffixLaw h) (P h) = 0 := by
      unfold prob
      apply Finset.sum_eq_zero
      intro w hw
      have hb : P h w = false := by
        cases he : P h w
        · rfl
        · have h := hSupport h hh w hw he
          simp [hp] at h
      simp [hb,bit]
    simp [bit,hZero]
  · simpa [hp,bit] using hCond h hh hp

/-- In particular the raw-depth branch carries the full bare-seed
prefix factor, even though its suffix event need not succeed at all. -/
theorem annealed_raw_stop_bound {H : Type*} {W : H → Type*}
    (prefixLaw : OutcomeLaw H) (suffixLaw : (h : H) → OutcomeLaw (W h))
    (prefixOK : H → Bool) (P : (h : H) → W h → Bool)
    {p q τ : ℝ} (r : ℕ) (hq : 0 ≤ q) (hτ : 0 ≤ τ)
    (hSpread : prob prefixLaw prefixOK ≤ p^r)
    (hSupport : ∀ h ∈ prefixLaw.outcomes, ∀ w ∈ (suffixLaw h).outcomes,
      P h w = true → prefixOK h = true)
    (hDepth : ∀ h ∈ prefixLaw.outcomes, prefixOK h = true →
      prob (suffixLaw h) (P h) ≤ q^r*τ) :
    prob (compoundLaw prefixLaw suffixLaw) (fun x => P x.1 x.2) ≤ p^r*q^r*τ := by
  calc
    _ ≤ prob prefixLaw prefixOK*(q^r*τ) :=
      anneal_with_prefix_support prefixLaw suffixLaw prefixOK P hSupport hDepth
    _ ≤ p^r*(q^r*τ) := mul_le_mul_of_nonneg_right hSpread (by positivity)
    _ = _ := by ring

end JSP960.BookJointSurvival

