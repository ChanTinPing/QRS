module

public import TerminalDegreeLateEnergySuffixAbs
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival PrefixMixture PrefixExpectation AnnealFixed RankPermutation GlobalRankLaw
open Catalog Eager Replay PriorCompetition PreparedCalibration PathLayout OffPathEnvelope WitnessMass PairScore FirstMoment PrefixCompletion
open MeasureTheory Set Filter
open scoped BigOperators Topology
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

set_option maxHeartbeats 1300000 in
theorem degree_late_host_pair_marginal_abs
    (T : Finset Offer) (G : Graph) (F : Finset Edge)
    (hF : F⊆G.toFinset) (hN : 2≤F.card) (hG : G.Nodup)
    {v : ℕ} (U : Finset ℕ) (labels : Fin v→ℕ) (hU : U=Finset.univ.image labels)
    (hCan : ∀ e∈F,e.1<e.2) (hKnown : ∀ e∈F,e.1∈U ∧ e.2∈U)
    (hFree : ∀ t : Offer,¬faceEdges t⊆F)
    (d n B : ℕ) (D : ℝ) (hD : 0<D)
    (hVert : ∀ t∈suffixCatalog T G,∀ x∈faceVerts t,x<n)
    (hB : ∀ e : HostEdge G,((physicalCatalog G (suffixCatalog T G).toFinset
      (suffixCatalog_eligible T G)).offers e).card≤B)
    (fuel : ℕ) (hf : Fintype.card (OfferType (suffixCatalog T G))≤fuel+1) (hd : d≤fuel+1)
    (hCal : ∀ X : Layout {e // e∈F} (suffixCatalog T G) fuel,
      (X.stem++X.left).length≤d → (X.stem++X.right).length≤d →
      ∀ get : Address {e // e∈F} G (suffixCatalog T G) fuel→ℝ,
      let foc (r : {e // e∈F}) : Finset (HostEdge G) := {⟨r.1,hF r.2⟩}
      pathConditions get (fuel+1) (rootCall X.r (foc X.r)) 1 (X.stem++X.left) →
      pathConditions get (fuel+1) (rootCall X.s (foc X.s)) 1 (X.stem++X.right) →
      SiteCalibrated X foc D (fuel+1))
    (r s : {e // e∈F}) :
    let focus (r : {e // e∈F}) : Finset (HostEdge G) := {⟨r.1,hF r.2⟩}
    let Q (r : {e // e∈F}) :=
      (callMass (rootCall (L:=fuel) (os:=suffixCatalog T G) r (focus r)) (fuel+1) 1).toReal
    let P (r : {e // e∈F}) := prob (suffixLaw T G) (fun w=>decide (r.1∈suffixTerminal T G w))
    let J (r s : {e // e∈F}) := prob (suffixLaw T G)
      (fun w=>decide (r.1∈suffixTerminal T G w∧s.1∈suffixTerminal T G w))
    let R := t4Risk F U labels d n B D G
    r≠s →
    |P r-Q r|≤R ∧ |P s-Q s|≤R ∧ |J r s-Q r*Q s|≤R := by
  classical
  intro focus Q P J R hrs
  have hsel (tags : List {e // e∈F}) :
      |prob (suffixLaw T G) (fun w=>decide (∀ q∈tags,q.1∈suffixTerminal T G w)) -
        ∏ q∈tags.toFinset,Q q|≤R := by
    have h := degree_late_host_selected_suffix_abs T G F hF hN hG U labels hU hCan hKnown hFree
      d n B D hD hVert hB fuel hf hd hCal tags
    dsimp only at h
    have hEq (w : SuffixRanks T G) : t4RootTerminalTest tags focus (suffixTerminal T G w) =
        decide (∀ q∈tags,q.1∈suffixTerminal T G w) := by
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq,t4RootTerminalTest_spec]
      simp [focus,physicalFocus]
    change |prob (suffixLaw T G) (fun w=>t4RootTerminalTest tags focus (suffixTerminal T G w)) - ∏ q∈tags.toFinset,Q q|≤R at h
    simpa only [hEq] using h
  refine ⟨?_,?_,?_⟩
  · simpa [P] using hsel [r]
  · simpa [P] using hsel [s]
  · have h := hsel [r,s]
    simpa [J,hrs] using h

#print axioms degree_late_host_pair_marginal_abs
end
end JSP960.BookPrivateCavity.SameM
