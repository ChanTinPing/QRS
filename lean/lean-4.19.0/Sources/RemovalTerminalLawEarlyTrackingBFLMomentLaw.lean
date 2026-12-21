module

public import RemovalTerminalLawEarlyTrackingBFLMomentRoster
public import RemovalTerminalLawEarlyTrackingPhaseSpread
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P

noncomputable def guardedHostMean (T : Finset Offer) (good : ℕ→Graph→Prop)
    (score : Graph→ℝ) : ℕ→ℕ→Graph→ℝ
  | 0,i,g => if good i g then score g else 0
  | n+1,i,g => if good i g then
      (∑ u∈liveProposals T g,guardedHostMean T good score n (i+1) (removeOffer g u))/
        ((liveProposals T g).card:ℝ) else 0

noncomputable def hostSeedIndicator (F : Finset Edge) (g : Graph) : ℝ :=
  if ∀ e∈F,e∈g then 1 else 0

theorem guardedHostMean_seed_failed (T : Finset Offer) (good : ℕ→Graph→Prop)
    (F : Finset Edge) (n i : ℕ) (g : Graph) (h : ¬∀ e∈F,e∈g) :
    guardedHostMean T good (hostSeedIndicator F) n i g=0 := by
  induction n generalizing i g with
  | zero =>
    rw [guardedHostMean]
    split
    · rw [hostSeedIndicator,ite_eq_right h]
    · rfl
  | succ n ih =>
    by_cases H : good i g
    · rw [guardedHostMean,ite_eq_left H]
      have hw (u : Offer) : ¬∀ e∈F,e∈removeOffer g u := by
        intro h'
        exact h (fun e he => mem_of_mem_remove (h' e he))
      simp [ih _ _ (hw _)]
    · simp [guardedHostMean,H]

theorem guardedHostMean_seed (T : Finset Offer) (good : ℕ→Graph→Prop)
    (F : Finset Edge) (n i : ℕ) (g : Graph) :
    guardedHostMean T good (hostSeedIndicator F) n i g=guardedSeedSurvival T F good n i g := by
  induction n generalizing i g with
  | zero =>
    by_cases H : good i g <;> by_cases h : ∀ e∈F,e∈g <;>
      simp [guardedHostMean,hostSeedIndicator,guardedSeedSurvival,H]
  | succ n ih =>
    by_cases H : good i g
    · by_cases h : ∀ e∈F,e∈g
      · rw [guardedHostMean,ite_eq_left H,guardedSeedSurvival,ite_eq_left ⟨H,h⟩]
        simp only [ih]
      · rw [guardedHostMean_seed_failed T good F (n+1) i g h,
          guardedSeedSurvival_failed T F good (n+1) i g (fun hh => h hh.2)]
    · rw [guardedHostMean,ite_eq_right H,
        guardedSeedSurvival_failed T F good (n+1) i g (fun hh => H hh.1)]

theorem guardedHostMean_finite_sum {I : Type*} (T : Finset Offer) (good : ℕ→Graph→Prop)
    (A : Finset I) (score : I→Graph→ℝ) (n i : ℕ) (g : Graph) :
    guardedHostMean T good (fun G => ∑ f∈A,score f G) n i g=
      ∑ f∈A,guardedHostMean T good (score f) n i g := by
  induction n generalizing i g with
  | zero =>
    by_cases H : good i g <;> simp [guardedHostMean,H]
  | succ n ih =>
    by_cases H : good i g
    · simp only [guardedHostMean,ite_eq_left H,ih]
      rw [←Finset.sum_div]
      congr 1
      exact Finset.sum_comm
    · simp [guardedHostMean,H]

theorem guardedHostMean_mono (T : Finset Offer) (good : ℕ→Graph→Prop)
    (f h : Graph→ℝ) (H : ∀ g,f g≤h g) (n i : ℕ) (g : Graph) :
    guardedHostMean T good f n i g≤guardedHostMean T good h n i g := by
  induction n generalizing i g with
  | zero =>
    by_cases hg : good i g <;> simp [guardedHostMean,hg,H g]
  | succ n ih =>
    by_cases hg : good i g
    · simp only [guardedHostMean,ite_eq_left hg]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ => ih _ _) (Nat.cast_nonneg _)
    · simp [guardedHostMean,hg]

theorem guardedHostMean_mul (T : Finset Offer) (good : ℕ→Graph→Prop)
    (f : Graph→ℝ) (C : ℝ) (n i : ℕ) (g : Graph) :
    guardedHostMean T good (fun g => C*f g) n i g=C*guardedHostMean T good f n i g := by
  induction n generalizing i g with
  | zero =>
    by_cases hh : good i g <;> simp [guardedHostMean,hh]
  | succ n ih =>
    by_cases hh : good i g
    · simp only [guardedHostMean,ite_eq_left hh,ih,←Finset.mul_sum,mul_div_assoc]
    · simp [guardedHostMean,hh]

end JSP960.RemovalTerminalLaw
