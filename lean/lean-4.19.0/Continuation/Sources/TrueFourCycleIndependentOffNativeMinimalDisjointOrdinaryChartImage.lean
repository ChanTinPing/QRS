module

public import TrueFourCycleIndependentOffNativeMinimalDisjointOrdinaryPacket
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem off_native_minimal_ordinary_actual_chart_paid_mem (equal : Bool) (N d : ℕ) (A : Finset Offer) (G : Graph)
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
      (¬Set.InjOn C.φ ↑U) →
      (equal=false → degreeGateWordEnd (degreeGateOrderedState root) V≠
        degreeGateWordEnd (degreeGateOrderedState root) W) →
      offNativeMinimalRepeatQuota equal≤U.card-(U.image C.φ).card → V.length+W.length≤d →
      offExposeEndpoints e∪offExposeEndpoints f⊆U →
      Set.InjOn C.φ ↑(offExposeEndpoints e) → Set.InjOn C.φ ↑(offExposeEndpoints f) →
      U.card-(U.image C.φ).card=(offExposeEndpoints e∪offExposeEndpoints f).card-
        ((offExposeEndpoints e∪offExposeEndpoints f).image C.φ).card →
      (∃ q,OffNativeLiteralFirstRepeat C (X.toFinset∪Y.toFinset) q ∧
        OffNativeLiteralOrdinarySpoke C (X.toFinset∪Y.toFinset) q) →
      (root,(V,W),C.physical m)∈offNativeMinimalOrdinaryPaidImage equal N d A G V.length W.length k := by
  intro e f he hf V W X Y U root hU k hCut hInj hUnequal hDef hDepth hSub hIE hIF hSat hOrd
  let T := liveProposals A G
  have hTA : T ⊆ A := filter_subset _ _
  have hV := degree_gate_allowed_word_monotone T A hTA _ _ _ (degree_gate_address_allowed C hs T hT e he)
  have hW := degree_gate_allowed_word_monotone T A hTA _ _ _ (degree_gate_address_allowed C hs T hT f hf)
  have hEq (j : ℕ) (hj : ∀ i,DegreeGateSharedIndex V W i ↔ i < j) : j=k := by
    by_cases h : j<k
    · exact False.elim ((Nat.lt_irrefl j) ((hj j).mp ((hCut j).mpr h)))
    · by_cases h' : k<j
      · exact False.elim ((Nat.lt_irrefl k) ((hCut k).mp ((hj k).mpr h')))
      · omega
  obtain ⟨j,hj,hj',hsj,j₁,h₁,j₂,h₂,q,hq,hqR,hR,xChord,I,Q,hx,hxN,hAbsent,hRt,hRep,hFresh,hStock⟩ := off_native_actual_chart_paid_multiplicity N A G
    C hs hUnique hTri hT hRoot hRG d (offNativeMinimalRepeatQuota equal) m n hm hn hDistinct hType hU hInj hDef hDepth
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
  let O := (degreeGateReindexTrace F Z).map Prod.snd
  have hO : O.length=V.length+(W.length-k) := by
    unfold O
    rw [List.length_map,degreeGateReindexTrace,List.length_map]
    have hSet : Z.toFinset=range (V.length+(W.length-k)) := by
      ext i
      rw [List.mem_toFinset,mem_range]
      exact degree_gate_repeat_schedule_mem _ _ _ hq hR i
    rw [←Finset.card_range (n:=(V.length+(W.length-k))),←hSet]
    exact (List.toFinset_card_of_nodup (degree_gate_repeat_schedule_nodup _ _ _ hqR)).symm
  have hAll : ∀ i<V.length+(W.length-k),i∈Z :=
    fun i hi=>(degree_gate_repeat_schedule_mem _ _ _ hq hR i).mpr hi
  have hM : degreeGateForkMatches A (degreeGateCountRoot I) V.length W.length k
      (degreeGateForkBit D) D.2 Z O (V,W) := by rwa [hRt]
  have hEnds := degree_gate_count_decoded_ends_exact A V.length W.length k hj
    (degreeGateForkBit D) D.2 q R hq hR O I V W hM
  let ends := degreeGateCountDecodedEnds (N:=N) (s:=R.card) A V.length W.length k (degreeGateForkBit D) D.2 Z
  change ends I O=_ at hEnds
  rw [hRt] at hEnds
  have hdif : equal=false → canonicalEdge (ends I O).1.1 (ends I O).1.2 ≠
      canonicalEdge (ends I O).2.1 (ends I O).2.2 := by
    intro heq
    rw [hEnds]
    change canonicalEdge (degreeGateWordEnd (degreeGateOrderedState root) V).1
      (degreeGateWordEnd (degreeGateOrderedState root) V).2 ≠ canonicalEdge
      (degreeGateWordEnd (degreeGateOrderedState root) W).1
      (degreeGateWordEnd (degreeGateOrderedState root) W).2
    rw [degree_gate_terminal_word_end_canonical A root none V hV,
      degree_gate_terminal_word_end_canonical A root none W hW]
    exact hUnequal heq
  let P := degreeGateReindexPlan (degreeGateForkPlan k (V.length-k) (W.length-k) D) Z
  have hNarrow : (I,O,C.physical m) ∈
      offNativeActualMultiRepeatPaidInventory N R.card d A Q P xChord
        (degreeGateCountReplayParent P) degreeGateCountPrefix
        (offNativeDisjointDecodedMarks equal A G V.length W.length k (degreeGateForkBit D) D.2 Z) G := by
    unfold offNativeActualMultiRepeatPaidInventory at hStock ⊢
    obtain ⟨I',hI,hI'⟩ := mem_biUnion.mp hStock
    obtain ⟨O',hO',hτ⟩ := mem_biUnion.mp hI'
    obtain ⟨τ',hτ',heq⟩ := mem_image.mp hτ
    cases heq
    obtain ⟨hLive,h₁,h₂⟩ := mem_filter.mp hτ'
    have hM' := off_native_disjoint_decoded_mark_mem equal A G V.length W.length k
      (degreeGateForkBit D) D.2 Z I O (C.physical m) hLive h₁ h₂ hdif
    exact mem_biUnion.mpr ⟨I,hI,mem_biUnion.mpr ⟨O,hO',mem_image.mpr ⟨_,hM',rfl⟩⟩⟩
  have hIn := off_native_minimal_ordinary_packet_insert equal N d A G V.length W.length k D Tj
    Q xChord O (C.physical m) I ((degree_gate_host_chord_slots_mem _ _ _).mpr ⟨hx,hxN,hAbsent⟩)
    hO hRep hFresh hNarrow
  have hDec := (degree_gate_count_decode_exact A V.length W.length k hj _ _ Z hAll O I
      (C.physical m) V W hM).trans
    (congrArg (fun r : Edge => (r,(V,W),C.physical m)) hRt)
  have hPlans : D∈offNativeMinimalSixSlotPlans k (V.length-k) (W.length-k) :=
    off_native_ordinary_actual_chart_six_slot_plan C hs hUnique hTri hRoot m n hm hn hDistinct hType
      hInj hSub hIE hIF hSat hOrd k hj hj' hCut
  change _ = (root,(V,W),C.physical m) at hDec
  refine mem_biUnion.mpr ⟨D,hPlans,mem_biUnion.mpr ⟨Tj,hTj,?_⟩⟩
  rw [←hDec]
  exact hIn

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
