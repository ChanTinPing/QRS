module

public import BookPrivateCavitySameMStaticPositiveT4Risk
public import TerminalDegreeLateEnergyHostRank
public import TerminalDegreeLateEnergyWitnessScore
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
theorem degree_late_host_selected_suffix_abs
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
    (tags : List {e // e∈F}) :
    let Root := {e // e∈F}
    let focus (r : Root) : Finset (HostEdge G) := {⟨r.1,hF r.2⟩}
    |prob (suffixLaw T G) (fun r=>t4RootTerminalTest tags focus (suffixTerminal T G r)) -
      ∏ r∈tags.toFinset,
        (callMass (rootCall (L:=fuel) (os:=suffixCatalog T G) r (focus r)) (fuel+1) 1).toReal| ≤
      t4Risk F U labels d n B D G := by
  classical
  let Root := {e // e∈F}
  let os := suffixCatalog T G
  let focus (r : Root) : Finset (HostEdge G) := {⟨r.1,hF r.2⟩}
  have hFoc (r : Root) : physicalFocus (focus r)={r.1} := by simp [focus,physicalFocus]
  let : Nontrivial Root := Fintype.one_lt_card_iff_nontrivial.mp (by
    change 1<Fintype.card {e // e∈F}
    simpa only [Fintype.card_coe] using Nat.lt_of_succ_le hN)
  have hRank := degree_late_host_rank_coupling (L:=fuel) (g:=G) (os:=os) tags
    (Fintype.equivFin (OfferType os)).symm (fun t ht=>suffixCatalog_eligible T G t (List.mem_toFinset.mpr ht))
      hG focus (fuel+1) hf
  have hClock := degree_late_pointwise_witness_score (g:=G) (os:=os) (L:=fuel) tags focus Subtype.val hFoc
    Subtype.val_injective (fuel+1) d n B le_rfl hd 1 hD F U labels hF hCan hKnown hFree
      (fun r=>r.2) hU hVert (suffixCatalog_eligible T G) hB hCal
  have hW : (∑ r : Root,∑ s : Root,
      (2*(((scale D)^3/((3:ℝ)/4)^2)*coeff (4*(B:ℝ)*timeBudget D) d)+
        (if seedExtra G F U then 1 else 0)+t4ShortScore Subtype.val F labels r s d n D G)) =
      t4Risk F U labels d n B D G := by
    have hp : ∀ e∈F,e∈G := fun e he=>List.mem_toFinset.mp (hF he)
    simp only [t4Risk,pay,ite_eq_left hp,hF,true_and]
    apply Finset.sum_congr (by ext r; exact ⟨fun _=>Finset.mem_attach _ _,fun _=>Finset.mem_univ _⟩)
    intro r _
    apply Finset.sum_congr (by ext r; exact ⟨fun _=>Finset.mem_attach _ _,fun _=>Finset.mem_univ _⟩)
    intro s _
    rfl
  exact hRank.trans (hClock.trans_eq hW)

#print axioms degree_late_host_selected_suffix_abs
end
end JSP960.BookPrivateCavity.SameM
