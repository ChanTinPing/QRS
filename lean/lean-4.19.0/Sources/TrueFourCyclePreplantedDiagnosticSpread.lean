module

public import TrueFourCyclePreplantedPathCore
public import BookJointSurvivalPaddedPrefixSpread
@[expose] public section

/-! The additional physical diagnostic is charged in the *same*
accepted-prefix density bound as the entire path and its selected
external incoming ancestors. No division by a core probability, or
second spread estimate conditional on core presence, is used. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.AnnealFixed
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def preplantedPathPlusDiagnostic {L : ℕ} (v : ℕ) (xs : Fin (L+1) ↪ ℕ)
    (outside : Finset Edge) (f : Edge) : Finset Edge :=
  insert f (conePathCore v xs ∪ outside)

theorem preplanted_path_plus_diagnostic_card {L b : ℕ} (v : ℕ) (xs : Fin (L+1) ↪ ℕ)
    (hv : ∀ i, v ≠ xs i) (hL : 2 ≤ L) {outside : Finset Edge} {f : Edge}
    (hOut : Disjoint (conePathCore v xs) outside) (hCard : outside.card = 2*b)
    (hF : f ∉ conePathCore v xs ∪ outside) :
    (preplantedPathPlusDiagnostic v xs outside f).card = 3+2*(L-1+b)+2 := by
  unfold preplantedPathPlusDiagnostic
  rw [Finset.card_insert_of_not_mem hF,Finset.card_union_of_disjoint hOut,
    conePathCore_card v xs hv hL,hCard]
  omega

theorem accepted_prefix_preplanted_path_diagnostic_spread
    (T : Finset Offer) (g : Graph) (good : ℕ → Graph → Prop) (cap steps : ℕ)
    {n m₀ δ ell : ℝ} (hn : 0 < n) (hm : 0 < m₀-3*(steps:ℝ))
    (hδ : 0 ≤ δ) (he : 0 ≤ ell)
    (hGuard : InducedSpreadTracker T good cap steps n m₀ δ ell)
    (hCanon : ∀ e ∈ g.toFinset,e.1 < e.2)
    (hSmall : inducedSpreadLoss cap n ((m₀-3*(steps:ℝ))/m₀) δ ell ≤ 1)
    {L b : ℕ} (v : ℕ) (xs : Fin (L+1) ↪ ℕ) (hv : ∀ i, v ≠ xs i) (hL : 2 ≤ L)
    {outside : Finset Edge} {f : Edge} (hOut : Disjoint (conePathCore v xs) outside)
    (hCard : outside.card = 2*b) (hF : f ∉ conePathCore v xs ∪ outside)
    (hCap : 3+2*(L-1+b)+2 ≤ cap) :
    prob (prefixLaw T steps g)
      (bareSeed (host g) (fun w => decide (traceGood good 0 g w))
        (preplantedPathPlusDiagnostic v xs outside f)) ≤
      (paddedPrefixDensity cap steps n m₀ δ ell)^(3+2*(L-1+b)+2) := by
  have h := preplanted_path_plus_diagnostic_card v xs hv hL hOut hCard hF
  have hc : (preplantedPathPlusDiagnostic v xs outside f).card ≤ cap := h.trans_le hCap
  simpa only [h] using (prefix_induced_spread_padded T g good cap steps hn hm hδ he
     hGuard hCanon hSmall (preplantedPathPlusDiagnostic v xs outside f) hc)

end
end JSP960.TrueFourCycle
