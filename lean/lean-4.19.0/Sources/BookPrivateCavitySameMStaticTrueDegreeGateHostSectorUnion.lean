module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostSectorImages
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

abbrev DegreeGateRepeatPattern (l r k : ℕ) := Fin (l+1) × Fin (r+1) × Fin (l+(r-k))

def degreeGateRepeatPatterns (l r k : ℕ) : Finset (DegreeGateRepeatPattern l r k) :=
  univ.filter fun j =>
    let R := degreeGateEarlierForkSlots l j.1.val j.2.1.val k
    j.2.2.val ∉ R ∧ R⊆range (l+(r-k))

theorem degree_gate_repeat_patterns_card (l r k : ℕ) :
    (degreeGateRepeatPatterns l r k).card ≤ (l+1)*(r+1)*(l+(r-k)) := by
  apply (card_filter_le _ _).trans
  simp [DegreeGateRepeatPattern,Nat.mul_assoc]

def degreeGateMarkedSectorImage (N : ℕ) (A : Finset Offer) (G : Graph) (l r k : ℕ) :
    Finset DegreeGateHostMarkedObject :=
  (univ : Finset (DegreeGateForkPlanCode k (l-k) (r-k))).biUnion fun D =>
    degreeGateInjectiveSectorImage N A G l r k D ∪
      (degreeGateRepeatPatterns l r k).biUnion fun j =>
        degreeGateRepeatedSectorImage N A G l r k j.1.val j.2.1.val j.2.2.val D

theorem degree_gate_actual_marked_sector_mem (N : ℕ) (A : Finset Offer) (G : Graph)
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
      (root,(V,W),C.physical m)∈degreeGateMarkedSectorImage N A G V.length W.length k := by
  intro e f he hf V W X Y U root hU k hCut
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
  by_cases hInj : Set.InjOn C.φ ↑U
  · obtain ⟨j,hj,_,hsj,hCount⟩ := degree_gate_actual_injective_sector N A G
      C hs hUnique hTri hT hRG m n hm hn hDistinct hType hU hInj
    have hEq' : j=k := hEq j hsj
    subst j
    let F := degreeGatePhysicalForkMergedTrace root V W k
    let D := degreeGatePhysicalForkCode root V W k hj
    let Z := List.range (V.length+(W.length-k))
    have hF : F.length=V.length+(W.length-k) := by
      simp [F,degreeGatePhysicalForkMergedTrace,degree_gate_oriented_trace_length,degreeGateRealWordTrace]
    have hId : degreeGateReindexTrace F Z=F := by unfold Z; rw [←hF,degree_gate_reindex_trace_range]
    have hMatch := degree_gate_actual_fork_matches A root V W k hj hV hW (fun i hi=>(hCut i).mpr hi) Z
    change degreeGateForkMatches A root V.length W.length k (degreeGateForkBit D) D.2 Z
      ((degreeGateReindexTrace F Z).map Prod.snd) (V,W) at hMatch
    rw [hId] at hMatch
    exact mem_biUnion.mpr ⟨D,mem_univ _,mem_union_left _
      (degree_gate_injective_sector_image_mem N A G root V.length W.length k hj D _
        (C.physical m) V W hMatch hCount)⟩
  · obtain ⟨j,hj,_,hsj,j₁,h₁,j₂,h₂,q,hq,hqR,hR,hCount⟩ := degree_gate_actual_repeat_sector N A G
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
    exact mem_biUnion.mpr ⟨D,mem_univ _,mem_union_right _ (mem_biUnion.mpr ⟨Tj,hTj,
      degree_gate_repeated_sector_image_mem N A G root V.length W.length k j₁ j₂ q hj D
        ((degreeGateReindexTrace F Z).map Prod.snd) (C.physical m) V W hq hR hMatch hCount⟩)⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
