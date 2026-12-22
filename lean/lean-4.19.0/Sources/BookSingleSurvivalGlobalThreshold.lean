module

public import BookSingleSurvivalGlobalRankLaw
public import BookSingleSurvivalGatedMoment
@[expose] public section

/-! # The paired moment lower certificate holds for a single global rank -/
namespace JSP960.BookSingleSurvival.GlobalThreshold
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.CodegreeMomentAssembly JSP960.CodegreeDistinctOverlap JSP960.BookJointSurvival
open Catalog PrefixMixture GatedMoment GlobalRankLaw
open scoped BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def codegreeHit (U : Finset ℕ) (k : ℕ) (G : Graph) : Bool :=
  decide (∃ A ∈ U.powersetCard 2, k ≤ (commonNeighbors U A (fun x y => edge x y ∈ G)).card)

theorem mixed_codegree_hit_eq_threshold (T : Finset Offer) (steps : ℕ)
    (g : Graph) (U : Finset ℕ) (k : ℕ) :
    prob (mixedLaw T steps g) (fun w => codegreeHit U k (mixedGraph T steps g w)) =
      ∑ w ∈ (mixedLaw T steps g).outcomes,
        if ∃ A ∈ U.powersetCard 2, k ≤ (commonNeighbors U A
          (fun x y => edge x y ∈ mixedGraph T steps g w)).card
        then (mixedLaw T steps g).weight w else 0 := by
  unfold prob
  apply Finset.sum_congr rfl
  intro w _
  unfold codegreeHit
  split
  · rename_i h
    simp only [h,decide_true,bit,ite_true,mul_one]
  · rename_i h
    simp only [h,decide_false,bit,Bool.false_eq_true,ite_false,mul_zero]

/-- This is the probability for the original single global rank on
the entire proposal roster. The common prefix gate was used only
inside the two-book method, not added to the graph threshold. -/
theorem original_global_rank_max_codegree_lower
    (T : Finset Offer) (good : ℕ → Graph → Prop) (steps i : ℕ) (g : Graph)
    (hg : g.Nodup) {m : ℕ} (e : Fin m ≃ OfferType T.toList)
    (U : Finset ℕ) (k : ℕ) (p sep mult a lam L : ℝ)
    (hp : 0 < p) (hs : 0 ≤ sep) (hm : 0 ≤ mult)
    (ha : 1 ≤ a) (hq : p⁻¹ ≤ a * Real.sqrt U.card)
    (hk : 2 ≤ k) (hn : 2*(k+1) ≤ U.card)
    (hSparse : a*(2*(k:ℝ))^2 ≤ Real.sqrt U.card)
    (hlam : (U.card:ℝ)*p^2 ≤ lam) (hL₀ : 0 ≤ L)
    (hL : L ≤ first (mixedLaw T steps g) (allSecondBooks U k) (mixedGatedHit T steps i g good))
    (hSep : ∀ b ∈ allSecondBooks U k, ∀ c ∈ allSecondBooks U k,
      overlapSize b.1 b.2 c = 0 →
        prob (mixedLaw T steps g) (fun w => mixedGatedHit T steps i g good w b &&
          mixedGatedHit T steps i g good w c) ≤ (1+sep)*p^(4*k))
    (hOverlap : ∀ b ∈ allSecondBooks U k, ∀ c ∈ allSecondBooks U k,
      0 < overlapSize b.1 b.2 c →
        prob (mixedLaw T steps g) (fun w => mixedGatedHit T steps i g good w b &&
          mixedGatedHit T steps i g good w c) ≤ mult*p^(4*k-sharedEdges b.1 b.2 c)) :
    L^2 ≤ (prob (rankOutcomeLaw e) (fun r => codegreeHit U k (terminalGraph g Subtype.val r))) *
      ((1+sep+mult*distinctCost U.card k a)*(mass U.card k p)^2 +
        mult*mass U.card k p * Real.exp (2*Real.sqrt (lam*k))) := by
  have h := actual_max_codegree_lower_with_aggregate T good steps i g U k p sep mult a lam L
    hp hs hm ha hq hk hn hSparse hlam hL₀ hL hSep hOverlap
  rw [←mixed_codegree_hit_eq_threshold T steps g U k] at h
  have he : prob (mixedLaw T steps g) (fun w => codegreeHit U k (mixedGraph T steps g w)) =
      prob (rankOutcomeLaw e) (fun r => codegreeHit U k (terminalGraph g Subtype.val r)) :=
    mixed_terminal_probability_eq_one_rank T steps g hg (codegreeHit U k) e
  rwa [he] at h

end
end JSP960.BookSingleSurvival.GlobalThreshold

