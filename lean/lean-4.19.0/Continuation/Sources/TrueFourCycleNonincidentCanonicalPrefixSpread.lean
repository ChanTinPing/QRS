module

public import TrueFourCycleNonincidentCodeSupportCap
public import BookJointSurvivalPaddedPrefixSpread
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.CodegreeMomentAssembly
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

/-- Pays a canonical nonincident word under the original prefix law using
its fully decoded, host-independent set of physical edge requirements.
The endpoint gate is a stopped predicate, not a conditioned prefix law. -/
theorem actual_nonincident_canonical_prefix_spread
    (T : Finset Offer) (g : Graph) (good : ℕ→Graph→Prop)
    (n cap steps k : ℕ) {m₀ δ ell : ℝ}
    (hn : 0<n) (hm : 0<m₀-3*(steps:ℝ)) (hδ : 0≤δ) (he : 0≤ell)
    (tracker : InducedSpreadTracker T good cap steps n m₀ δ ell)
    (hcanon : ∀ e∈g.toFinset,e.1<e.2)
    (hsmall : inducedSpreadLoss cap n ((m₀-3*(steps:ℝ))/m₀) δ ell≤1)
    (z : Offer) (seed : Finset Edge) (y : ℕ)
    (hcap : seed.card+3*k≤cap)
    (ℓ b : ℕ) (hℓ : ℓ≤k) (c : NonincidentPaidCode n ℓ b 1520) :
    let F := nonincidentCanonicalSupport seed z (faceVerts z∪{y}).toList c
    prob (prefixLaw T steps g) (fun h=>decide (traceGood good 0 g h) &&
        decide (F⊆(host g h).toFinset))
      ≤(paddedPrefixDensity cap steps n m₀ δ ell)^F.card := by
  classical
  dsimp only
  let F := nonincidentCanonicalSupport seed z (faceVerts z∪{y}).toList c
  have hF : F.card≤cap := (nonincident_canonical_code_support_cap seed z _ c).trans
    ((Nat.add_le_add_left (Nat.mul_le_mul_left 3 hℓ) _).trans hcap)
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have h := prefix_induced_spread_padded T g good cap steps hn' hm hδ he tracker hcanon hsmall F hF
  simpa only [bareSeed] using! h

end
end JSP960.TrueFourCycle
