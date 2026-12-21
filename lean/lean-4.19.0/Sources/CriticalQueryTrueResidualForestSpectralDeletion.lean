module

public import CriticalQueryTrueResidualForestSpectralProbability
public import BookSingleSurvivalRankPermutation
public import BookPrivateCavityPhysicalComplete
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.HistoryExpectation
open JSP960.BookSingleSurvival.RankPermutation
noncomputable section

local instance (P : Prop) : Decidable P := Classical.propDecidable P

/-- Literal host after restricting the actual removal-process edge list to
the original labels. Undirected adjacency uses the same canonical edge. -/
def removalSimpleGraph (n : ℕ) (g : Graph) : SimpleGraph (Fin n) where
  Adj x y := x≠y ∧ canonicalEdge x.val y.val∈g
  symm x y h := ⟨h.1.symm,by simpa only [canonicalEdge,min_comm,max_comm] using h.2⟩
  loopless x h := h.1 rfl

theorem removal_simple_initial_complete (n : ℕ) :
    removalSimpleGraph n (physicalCompleteGraph n) = ⊤ := by
  ext x y
  constructor
  · exact fun h=>h.1
  · intro h
    exact ⟨h,physicalCompleteGraph_pair n x y h⟩

def removalDegreeReward (n : ℕ) (g : Graph) : ℝ :=
  forestActualMeanDegree (univ : Finset (Fin n)) (removalSimpleGraph n g)

def removalSixWalkReward (n : ℕ) (g : Graph) : ℝ :=
  forestClosedSixMass (univ : Finset (Fin n)) (forestAdjMatrix (removalSimpleGraph n g))

def removalDegreeFailReward (n : ℕ) (d a : ℝ) (g : Graph) : ℝ :=
  bit (decide (¬forestDegreeAtMeanOK (univ : Finset (Fin n)) (removalSimpleGraph n g) d a))

def removalSpectralFailReward (n : ℕ) (scale : ℝ) (g : Graph) : ℝ :=
  bit (decide (¬forestSpectralOpOK (univ : Finset (Fin n)) (removalSimpleGraph n g) scale))

/-- Literal uniform-accepted-triangle deletion, with its actual terminal
edge list, not a newly defined random graph. Supplied real-valued terminal
moments are taken under the same accepted-triangle law as the conclusion. -/
theorem removal_uniform_spectral_of_moments (n : ℕ) (hn : 0<n)
    (T : Finset Offer) (g : Graph) (hg : g.Nodup) (fuel : ℕ) (hFuel : g.length≤fuel)
    (d u a : ℝ) (hd : 0<d) (hu : u≤1) (ha : 0<a) (ha1 : a≤1)
    (hMu : d*(1-u)≤greedyMean T (removalDegreeReward n) fuel g)
    (hTrace : greedyMean T (removalSixWalkReward n) fuel g≤d^6*(1+u)) :
    greedyMean T (removalSpectralFailReward n (26*d^2*a^(1/3:ℝ))) fuel g≤
      greedyMean T (removalDegreeFailReward n d a) fuel g+7*u/a := by
  let e := (Fintype.equivFin (OfferType T.toList)).symm
  let D := rankOutcomeLaw e
  let L := fun r : Fin (Fintype.card (OfferType T.toList)) ≃ OfferType T.toList => terminalGraph g Subtype.val r
  let H : Finset (Fin n) := univ
  have hn' : 0<(H.card:ℝ) := by simpa [H] using (show (0:ℝ)<(n:ℝ) from by exact_mod_cast hn)
  have he : ∀ q : Graph→ℝ,forestExpect D.outcomes D.weight (fun r=>q (L r)) =
      greedyMean T q fuel g := by
    intro q
    change JSP960.BookSingleSurvival.PrefixMixture.mean (rankOutcomeLaw e) (fun r=>q (terminalGraph g Subtype.val r))=_
    simpa only [Finset.toList_toFinset] using
      rankOutcome_mean_eq_greedy e (Finset.nodup_toList T) g hg q fuel hFuel
  have heP : ∀ (Q : Graph→Prop) (q : Graph→ℝ), (∀ g,q g=if Q g then 1 else 0) →
      (∑ r ∈ D.outcomes,if Q (L r) then D.weight r else 0) =
        greedyMean T q fuel g := by
    intro Q q hq
    rw [←he q]
    unfold forestExpect
    apply sum_congr rfl
    intro r hr
    change (if Q (L r) then D.weight r else 0)=D.weight r*q (L r)
    rw [hq]
    by_cases hQ : Q (L r) <;> simp only [if_pos,if_neg,if_false,if_true,hQ,mul_one,mul_zero]
  have hMain := forest_spectral_fail_mass D.outcomes D.weight (fun r=>removalSimpleGraph n (L r)) H
    d u a hd hu ha ha1 hn' D.weight_nonneg D.total
    (show d*(1-u)≤forestExpect D.outcomes D.weight (fun r=>removalDegreeReward n (L r)) from
      (he (removalDegreeReward n)).symm ▸ hMu)
    (show forestExpect D.outcomes D.weight (fun r=>removalSixWalkReward n (L r))≤d^6*(1+u) from
      (he (removalSixWalkReward n)).symm ▸ hTrace)
  have h1 := heP (fun g=>¬forestSpectralOpOK H (removalSimpleGraph n g) (26*d^2*a^(1/3:ℝ)))
    (removalSpectralFailReward n (26*d^2*a^(1/3:ℝ))) (by
      intro F
      unfold removalSpectralFailReward bit
      by_cases hh : forestSpectralOpOK H (removalSimpleGraph n F) (26*d^2*a^(1/3:ℝ))
      · dsimp only [H] at hh ⊢; simp [hh]
      · dsimp only [H] at hh ⊢; simp [hh])
  have h2 := heP (fun g=>¬forestDegreeAtMeanOK H (removalSimpleGraph n g) d a)
    (removalDegreeFailReward n d a) (by
      intro F
      unfold removalDegreeFailReward bit
      by_cases hh : forestDegreeAtMeanOK H (removalSimpleGraph n F) d a <;> (dsimp only [H] at hh ⊢; simp [hh]))
  change (∑ r ∈ D.outcomes,if ¬forestSpectralOpOK H (removalSimpleGraph n (L r)) (26*d^2*a^(1/3:ℝ))
      then D.weight r else 0) ≤
    (∑ r ∈ D.outcomes,if ¬forestDegreeAtMeanOK H (removalSimpleGraph n (L r)) d a
      then D.weight r else 0)+7*u/a at hMain
  calc
    _ = ∑ r ∈ D.outcomes,@ite ℝ (¬forestSpectralOpOK H (removalSimpleGraph n (L r)) (26*d^2*a^(1/3:ℝ)))
      (Classical.propDecidable _) (D.weight r) 0 := h1.symm
    _ ≤ (∑ r ∈ D.outcomes,@ite ℝ (¬forestDegreeAtMeanOK H (removalSimpleGraph n (L r)) d a)
      (Classical.propDecidable _) (D.weight r) 0)+7*u/a := by
      convert hMain using 1
      · apply sum_congr rfl
        intro r hr
        congr 1
      · congr 1
        apply sum_congr rfl
        intro r hr
        congr 1
    _ = _ := congrArg (fun x=>x+7*u/a) h2

end
end JSP960.CriticalQuery.FixedSample
