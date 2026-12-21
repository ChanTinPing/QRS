module

public import TrueFourCycleIndependentOffNativeNestedOneMarkPacketMean
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def offNativeNestedLeftPaidImage (N : ℕ) (A : Finset Offer) (G : Graph) (l r k : ℕ) (dummy : Offer) :
    Finset DegreeGateHostMarkedObject :=
  (univ : Finset (DegreeGateForkPlanCode k (l-k) (r-k))).biUnion fun D =>
      (degreeGateRepeatPatterns l r k).biUnion fun j =>
        offNativeNestedLeftRepeatedSectorImage N A G l r k j.1.val j.2.1.val j.2.2.val D dummy

theorem off_native_nested_left_actual_chart_paid_mem (N : ℕ) (A : Finset Offer) (G : Graph) (dummy : Offer)
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C) (hUnique : degreeGateUniqueBirthTop C)
    (hTri : degreeGateTrianglesAreBirths C) (hT : degreeGateTyped C (liveProposals A G))
    (hRoot : C.φ 0≠C.φ 1) (hRG : degreeGatePaintEdge C.φ (0,1)∈G)
    (m n : Offer) (hm : m∈C.roster) (hn : n∈C.roster)
    (hDistinct : m≠n) (hType : C.physical m=C.physical n) :
    let e := degreeGateBirthParent m
    let f := degreeGateBirthParent n
    let he := (C.live m hm).1
    let hf := (C.live n hn).1
    let V := degreeGateResourceAddress C hs e he
    let W := degreeGateResourceAddress C hs f hf
    let X := degreeGateAncestralBirths C hs e he
    let Y := degreeGateAncestralBirths C hs f hf
    let U := degreeGateEdgeVertices (degreeGatePositiveSupport (X.toFinset∪Y.toFinset))
    let root := (C.φ 0,C.φ 1)
    (∀ x∈U,C.φ x<N) → ∀ (k : ℕ), (∀ i,DegreeGateSharedIndex V W i ↔ i < k) →
      (¬Set.InjOn C.φ ↑U) → (∃ f, W[V.length]?=some (C.physical m,f)) →
      (root,(V,W),C.physical m)∈offNativeNestedLeftPaidImage N A G V.length W.length k dummy := by
  intro e f he hf V W X Y U root hU k hCut hInj hSlot
  obtain ⟨markEdge,hAt⟩ := hSlot
  let T := liveProposals A G
  have hSub : T ⊆ A := filter_subset _ _
  have hV := degree_gate_allowed_word_monotone T A hSub _ _ _ (degree_gate_address_allowed C hs T hT e he)
  have hW := degree_gate_allowed_word_monotone T A hSub _ _ _ (degree_gate_address_allowed C hs T hT f hf)
  have hEq (j : ℕ) (hj : ∀ i,DegreeGateSharedIndex V W i ↔ i < j) : j=k := by
    by_cases h : j<k
    · exact False.elim ((Nat.lt_irrefl j) ((hj j).mp ((hCut j).mpr h)))
    · by_cases h' : k<j
      · exact False.elim ((Nat.lt_irrefl k) ((hCut k).mp ((hj k).mpr h')))
      · omega
  obtain ⟨j,hj,_,hsj,j₁,h₁,j₂,h₂,q,hq,hqR,hR,hCount⟩ := degree_gate_actual_repeat_sector N A G
    C hs hUnique hTri hT hRoot hRG m n hm hn hDistinct hType hU hInj
  have hEq' : j=k := hEq j hsj
  subst j
  let F := degreeGatePhysicalForkMergedTrace root V W k
  let D := degreeGatePhysicalForkCode root V W k hj
  let R := degreeGateEarlierForkSlots V.length j₁ j₂ k
  let Z := degreeGateRepeatSchedule (V.length+(W.length-k)) q R
  let Tj : DegreeGateRepeatPattern V.length W.length k :=
    (⟨j₁,Nat.lt_succ_of_le h₁⟩,⟨j₂,Nat.lt_succ_of_le h₂⟩,⟨q,hq⟩)
  have hTj : Tj∈degreeGateRepeatPatterns V.length W.length k :=
    mem_filter.mpr ⟨mem_univ _,hqR,hR⟩
  have hMatch := degree_gate_actual_fork_matches A root V W k hj hV hW (fun i hi=>(hCut i).mpr hi) Z
  exact mem_biUnion.mpr ⟨D,mem_univ _,mem_biUnion.mpr ⟨Tj,hTj,
    off_native_nested_left_repeated_sector_image_mem N A G dummy root V.length W.length k j₁ j₂ q hj D
      ((degreeGateReindexTrace F Z).map Prod.snd) (C.physical m) V W markEdge hq hR hMatch hCount hAt⟩⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
