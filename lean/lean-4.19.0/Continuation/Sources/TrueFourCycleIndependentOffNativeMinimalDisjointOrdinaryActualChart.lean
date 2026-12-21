module

public import TrueFourCycleIndependentOffNativeMinimalDisjointPhysicalEndpointLoss
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def OffNativeLiteralOrdinarySpoke (C : DegreeGateCoverChart) (X : Finset Offer) (q : Offer) : Prop :=
  let E := (degreeGatePositiveSupport (degreeGatePriorBirths X q.c)).image (degreeGatePaintEdge C.φ)
  degreeGatePaintEdge C.φ (q.a,q.c)∈E ∨ degreeGatePaintEdge C.φ (q.b,q.c)∈E

/-- Actual minimum-return selection, anchored at the unique
first repeat. Both original orders enter the finite six-slot
roster; the reverse case swaps only the arm labels of the lock
certificate, never the paid creation order itself. -/
theorem off_native_ordinary_actual_chart_six_slot_plan
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C) (hUnique : degreeGateUniqueBirthTop C)
    (hTri : degreeGateTrianglesAreBirths C) (hRoot : C.φ 0≠C.φ 1)
    (m n : Offer) (hm : m∈C.roster) (hn : n∈C.roster)
    (hDistinct : m≠n) (hType : C.physical m=C.physical n) :
    let e := degreeGateBirthParent m
    let f := degreeGateBirthParent n
    let he := (C.live m hm).1
    let hf := (C.live n hn).1
    let E := offExposeEndpoints e
    let F := offExposeEndpoints f
    let V := degreeGateResourceAddress C hs e he
    let W := degreeGateResourceAddress C hs f hf
    let X := (degreeGateAncestralBirths C hs e he).toFinset∪(degreeGateAncestralBirths C hs f hf).toFinset
    let U := degreeGateEdgeVertices (degreeGatePositiveSupport X)
    let root := (C.φ 0,C.φ 1)
    ¬Set.InjOn C.φ ↑U → E∪F⊆U → Set.InjOn C.φ ↑E → Set.InjOn C.φ ↑F →
    U.card-(U.image C.φ).card=(E∪F).card-((E∪F).image C.φ).card →
    (∃ q,OffNativeLiteralFirstRepeat C X q ∧ OffNativeLiteralOrdinarySpoke C X q) →
    ∀ (k : ℕ) (hk : k≤V.length), k≤W.length →
    (∀ j,DegreeGateSharedIndex V W j↔j<k) →
    degreeGatePhysicalForkCode root V W k hk∈offNativeMinimalSixSlotPlans k (V.length-k) (W.length-k) := by
  intro e f he hf E F V W X U root hNon hSub hE hF hSat hAt k hk hk' hCut
  obtain ⟨q,hq,x,hx,hAge,hColor,hSide,hInj,_⟩ :=
    off_native_minimal_first_paid_chord_and_cross_alias C hs hUnique hTri hRoot
      m n hm hn hDistinct hType E F hNon hSub hE hF hSat
  have hX := (degree_gate_two_mark_positive_ancestry C hs m n hm hn).1
  have hAnc := (degree_gate_two_mark_positive_ancestry C hs m n hm hn).2.1
  have hFirst : OffNativeLiteralFirstRepeat C X q :=
    ⟨hq,hInj,mem_image.mpr ⟨x,hx,hColor⟩⟩
  obtain ⟨q',hq',hSpoke⟩ := hAt
  have hQ := off_native_literal_first_repeat_unique C X hX hAnc hUnique q' q hq' hFirst
  subst q'
  obtain ⟨hLiftA,hLiftB⟩ := off_native_minimal_ordinary_spoke_lift C X hAnc q hq x hx hInj
  have hOrd : ∃ y∈offExposeEndpoints (degreeGateBirthParent q),
      canonicalEdge x y∈degreeGatePositiveSupport X := by
    have hPrior : degreeGatePriorBirths X q.c⊆X := filter_subset _ _
    rcases hSpoke with h|h
    · have hEdge := degree_gate_support_mono _ _ hPrior
        (hLiftA (by simpa [degreeGatePaintEdge,hColor] using h))
      exact ⟨q.a,by simp [offExposeEndpoints,degreeGateBirthParent],
        by simpa [canonicalEdge,min_comm,max_comm] using hEdge⟩
    · have hEdge := degree_gate_support_mono _ _ hPrior
        (hLiftB (by simpa [degreeGatePaintEdge,hColor] using h))
      exact ⟨q.b,by simp [offExposeEndpoints,degreeGateBirthParent],
        by simpa [canonicalEdge,min_comm,max_comm] using hEdge⟩
  obtain ⟨y,hy,hxy⟩ := hOrd
  obtain ⟨s,hs₀,hS,A,hA,_⟩ := off_short_actual_atlas_prefix_resource C hs (V.take k) (V.drop k) e he
    (List.take_append_drop k V).symm
  obtain ⟨t,ht₀,hT,B,hB,_⟩ := off_short_actual_atlas_prefix_resource C hs (W.take k) (W.drop k) f hf
    (List.take_append_drop k W).symm
  have hLens : (degreeGateResourceAddress C hs s hs₀).length=k := by simp [hS,Nat.min_eq_left hk]
  have hLent : (degreeGateResourceAddress C hs t ht₀).length=k := by simp [hT,Nat.min_eq_left hk']
  apply off_native_dual_locks_plan root V W k hk hk'
  rcases hSide with h|h
  · exact off_native_actual_ordinary_spoke_dual_locks C hs hUnique s t e f hs₀ ht₀ he hf
      A B hA hB k hLens hLent hCut x y q (hX hq) hAge h.1 h.2 hy hxy root rfl rfl
  · have hCut' : ∀ j,DegreeGateSharedIndex W V j↔j<k := by
      intro j
      have hSym : DegreeGateSharedIndex W V j↔DegreeGateSharedIndex V W j := by
        constructor <;> rintro ⟨hl,hr,heq⟩ <;> exact ⟨hr,hl,heq.symm⟩
      exact hSym.trans (hCut j)
    exact off_native_dual_locks_swap root W V k
      (off_native_actual_ordinary_spoke_dual_locks C hs hUnique t s f e ht₀ hs₀ hf he
        B A hB hA k hLent hLens hCut' x y q (hX hq) hAge h.1 h.2 hy
        (by simpa only [X,Finset.union_comm] using hxy) root rfl rfl)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
