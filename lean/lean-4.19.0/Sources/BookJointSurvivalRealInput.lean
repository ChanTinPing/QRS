module

public import BookJointSurvivalAssembly
@[expose] public section

/-!
# Inserting the stopped witness estimates into the real priority scan

The only process-specific hypotheses below are the uniform bounds for the
four stopped cases and the separate positive one-book lower estimate.
They refer to the original start law, one shared good event, and the actual
modified scan, not to a graph law chosen independently of each seed.
-/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.CodegreeMomentAssembly JSP960.CodegreeDistinctOverlap

def noSeedTriangle (F : Finset Edge) : Prop := ∀ t : Offer, ¬faceEdges t ⊆ F

def trueGraph {W : Type*} (start : W → Graph) (order : W → List Offer) (w : W) : Graph :=
  (scan (start w) (order w)).1

def comparisonGraph {W : Type*} (start : W → Graph) (order : W → List Offer)
    (F : Finset Edge) (w : W) : Graph :=
  (scan (start w) ((order w).filter (enabled F))).1

theorem seed_true_hit_le_comparison {W : Type*} (D : OutcomeLaw W)
    (good : W → Bool) (start : W → Graph) (order : W → List Offer) (F : Finset Edge)
    (hPrefix : ∀ w ∈ D.outcomes, (start w).Nodup) :
    prob D (seedHit good (trueGraph start order) F) ≤
      prob D (seedHit good (comparisonGraph start order F) F) := by
  apply prob_mono_on
  intro w hw hS
  simp only [seedHit,Bool.and_eq_true,decide_eq_true_eq] at hS ⊢
  have he := disable_preserves_real_positive F (start w) (order w) (hPrefix w hw) hS.2
  refine ⟨hS.1,?_⟩
  unfold comparisonGraph
  rw [he]
  exact hS.2

theorem triangle_seed_true_hit_zero {W : Type*} (D : OutcomeLaw W)
    (good : W → Bool) (start : W → Graph) (order : W → List Offer) (F : Finset Edge)
    (hPrefix : ∀ w ∈ D.outcomes, (start w).Nodup)
    (hCover : ∀ w ∈ D.outcomes, ∀ t, Eligible (start w) t → t ∈ order w)
    (hF : ¬noSeedTriangle F) :
    prob D (seedHit good (trueGraph start order) F) = 0 := by
  classical
  have ⟨t,ht⟩ : ∃ t : Offer, faceEdges t ⊆ F := by
    simpa only [noSeedTriangle,not_forall,not_not] using hF
  apply Finset.sum_eq_zero
  intro w hw
  have hGone := seeded_triangle_impossible F (start w) (order w) (hPrefix w hw)
    (hCover w hw) t ht
  simp [seedHit,trueGraph,hGone,bit]

/-- The normalized survival value at the thin start is at most the
benchmark density exactly, not merely to leading order. -/
theorem nominal_density_upper {n p : ℝ} (hn : 0 < n) :
    p * (Real.sqrt (1+2*n*p^2))⁻¹ ≤ (Real.sqrt (2*n))⁻¹ := by
  have hH : 0 < 1+2*n*p^2 := by positivity
  have hs0 : 0 < Real.sqrt (2*n) := Real.sqrt_pos.2 (by positivity)
  have hs1 : 0 < Real.sqrt (1+2*n*p^2) := Real.sqrt_pos.2 hH
  rw [← div_eq_mul_inv, ← one_div]
  apply (div_le_div_iff₀ hs1 hs0).2
  rw [one_mul]
  have h1 : (p * Real.sqrt (2*n))^2 = p^2*(2*n) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have h2 : (Real.sqrt (1+2*n*p^2))^2 = 1+2*n*p^2 := Real.sq_sqrt hH.le
  nlinarith

theorem relative_book_survival_of_stopped_ledgers {W : Type*} (D : OutcomeLaw W)
    (U : Finset ℕ) (k : ℕ) (good : W → Bool)
    (start : W → Graph) (order : W → List Offer)
    {n p q L B ε₀ δ τ d e : ℝ} {c : ℕ}
    (hc : 1 ≤ c) (hn : 0 < n) (hp : 0 ≤ p)
    (hq : q = (Real.sqrt (1+2*n*p^2))⁻¹)
    (hL : 1 ≤ L) (hqL : 1 ≤ q*L) (hB : 0 ≤ B)
    (hδ : 0 ≤ δ) (he : 0 ≤ e) (hx : p*B*L^c < 1)
    (hPrefix : ∀ w ∈ D.outcomes, (start w).Nodup)
    (hCover : ∀ w ∈ D.outcomes, ∀ t, Eligible (start w) t → t ∈ order w)
    (hLower : ∀ b ∈ allSecondBooks U k,
      (1-d)*((Real.sqrt (2*n))⁻¹)^(2*k) ≤
        prob D (fun w => graphBookHit good (trueGraph start order) w b))
    (hErr : ∀ r ≤ 4*k,
      (1+δ)^r * (1+ε₀ + (p*B*L^c)/(1-p*B*L^c)) + τ ≤ 1+e)
    (hStopped : ∀ F : Finset Edge, F.card ≤ 4*k →
      (∀ A, (within A F).card ≤ 4*A.card) → noSeedTriangle F →
      Nonempty (StoppedLedger D (seedHit good (comparisonGraph start order F) F)
        F.card c p q L B ε₀ δ τ)) :
    RelativeBookSurvival D U k
      (graphBookHit good (trueGraph start order))
      ((Real.sqrt (2*n))⁻¹) d e (1+e) := by
  classical
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hCal : p*q ≤ (Real.sqrt (2*n))⁻¹ := by rw [hq]; exact nominal_density_upper hn
  apply relative_book_survival_of_uniform_seeds _ _ _ _ _ _ _ _ hLower
  intro F hCard hSparse
  by_cases hf : noSeedTriangle F
  · obtain ⟨Ldg⟩ := hStopped F hCard hSparse hf
    calc
      _ ≤ prob D (seedHit good (comparisonGraph start order F) F) :=
        seed_true_hit_le_comparison D good start order F hPrefix
      _ ≤ (p*q)^F.card * ((1+δ)^F.card*(1+ε₀+(p*B*L^c)/(1-p*B*L^c))+τ) :=
        stopped_ledger_bound D _ Ldg hc hp hq0 hL hqL hB hδ hx
      _ ≤ (p*q)^F.card*(1+e) := mul_le_mul_of_nonneg_left (hErr _ hCard) (by positivity)
      _ ≤ _ := by
        rw [mul_comm ((p*q)^F.card)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hp hq0) hCal _) (by positivity)
  · rw [triangle_seed_true_hit_zero D good start order F hPrefix hCover hf]
    positivity

end JSP960.BookJointSurvival

