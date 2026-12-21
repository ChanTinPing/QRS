module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostChartPaidRoster
public import BookPrivateCavitySameMStaticTrueDegreeGateHostRepeatPrefix
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_repeat_paid_prefix_roster (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (hYellow : degreeGateUniqueBirthTop C) (hTri : degreeGateTrianglesAreBirths C)
    (T : Finset Offer) (hT : degreeGateTyped C T) (G : Graph) (hG : ∀ t∈T,Eligible G t)
    (N : ℕ) (hRoot : C.φ 0≠C.φ 1) (hRG : degreeGatePaintEdge C.φ (0,1)∈G)
    (m n : Offer) (hm : m∈C.roster) (hn : n∈C.roster)
    (hDistinct : m≠n) (hType : C.physical m=C.physical n) :
    let A := degreeGateAncestralBirths C hs (degreeGateBirthParent m) (C.live m hm).1
    let B := degreeGateAncestralBirths C hs (degreeGateBirthParent n) (C.live n hn).1
    let X := A.toFinset∪B.toFinset
    let F := degreeGatePositiveSupport X
    (∀ x∈degreeGateEdgeVertices F,C.φ x<N) →
    ¬Set.InjOn C.φ ↑(degreeGateEdgeVertices F) →
    ∃ q∈X,∃ i≤A.length,∃ j≤B.length,∃ k≤min i j,
      ∃ (D : DegreeGateForkPlanCode k (i-k) (j-k)) (x : Edge) (s : ℕ)
        (I : DegreeGatePlanLabels N s),
        let P := degreeGateForkPlan k (i-k) (j-k) D
        s=k+(i-k)+(j-k) ∧ x.1<x.2 ∧ x.2<s+2 ∧
          x∉degreeGateSlotTemplate (degreeGateSymbolicParents P s) ∧
          I∈degreeGatePaidPrefixRoster P x G ∧
          C.φ q.c∈ Finset.univ.image (fun w=>(I w).val) := by
  intro A B X F hU hNI
  obtain ⟨q,hq,i,hi,j,hj,hPrior,hInj,hOld,z,hZ,hZ₁,hZ₂,hPaid,hNew⟩ :=
    degree_gate_first_repeat_exact_paid_prefix C hs hYellow hTri hRoot m n hm hn hDistinct hType hNI
  let V := degreeGateResourceAddress C hs (degreeGateBirthParent m) (C.live m hm).1
  let W := degreeGateResourceAddress C hs (degreeGateBirthParent n) (C.live n hn).1
  have hVA : V.length=A.length := degree_gate_chart_word_length C hs T hT _ _
  have hWB : W.length=B.length := degree_gate_chart_word_length C hs T hT _ _
  obtain ⟨e,he,heW,heA⟩ := degree_gate_chart_word_take_resource C hs _ (C.live m hm).1 i (hVA.symm ▸ hi)
  obtain ⟨f,hf,hfW,hfB⟩ := degree_gate_chart_word_take_resource C hs _ (C.live n hn).1 j (hWB.symm ▸ hj)
  let V' := degreeGateResourceAddress C hs e he
  let W' := degreeGateResourceAddress C hs f hf
  have h'i : V'.length=i := by
    change V'=V.take i at heW
    simp [heW,Nat.min_eq_left (hVA.symm ▸ hi)]
  have h'j : W'.length=j := by
    change W'=W.take j at hfW
    simp [hfW,Nat.min_eq_left (hWB.symm ▸ hj)]
  obtain ⟨k,hk,hk',hCut⟩ := degree_gate_shared_has_cut V' W'
  let X' := (degreeGateAncestralBirths C hs e he).toFinset∪(degreeGateAncestralBirths C hs f hf).toFinset
  have hXY : X'=(A.take i).toFinset∪(B.take j).toFinset := by
    change degreeGateAncestralBirths C hs e he=A.take i at heA
    change degreeGateAncestralBirths C hs f hf=B.take j at hfB
    simp [X',heA,hfB]
  let U := degreeGateEdgeVertices (degreeGatePositiveSupport X')
  have hU' : ∀ x∈U,C.φ x<N := by
    intro x hx
    apply hU x
    obtain ⟨w,hw,hwx⟩ := mem_biUnion.mp hx
    have hSub : X'⊆X := by rw [hXY,←hPrior]; exact filter_subset _ _
    exact mem_biUnion.mpr ⟨w,degree_gate_support_mono _ _ hSub hw,hwx⟩
  have hOld' : C.φ q.c∈U.image C.φ := by simpa [U,hXY] using hOld
  have hQT : C.physical q∈T := by
    have hQR := (degree_gate_two_mark_positive_ancestry C hs m n hm hn).1 hq
    exact hT q hQR
  have hG' : canonicalEdge (C.φ z.1) (C.φ z.2)∈G :=
    eligible_iff_edges.mp (hG _ hQT) _ hPaid
  obtain ⟨x,s,I,hS,hX,hXN,hOutside,hMem,hImage,_⟩ :=
    degree_gate_chart_paid_prefix_roster C hs hYellow T hT G hG e f he hf N hRG k hk hk' hCut
      hU' (by change Set.InjOn C.φ ↑U; dsimp [U]; rw [hXY]; exact hInj) z.1 z.2
      (by change z.1∈U; dsimp [U]; rw [hXY]; exact hZ₁) (by change z.2∈U; dsimp [U]; rw [hXY]; exact hZ₂) hZ.ne hG'
      (by
        change degreeGatePaintEdge C.φ z∉(degreeGatePositiveSupport X').image (degreeGatePaintEdge C.φ)
        rw [hXY]
        exact hNew)
  have hki : k ≤ i := h'i ▸ hk
  have hkj : k ≤ j := h'j ▸ hk'
  let D : DegreeGateForkPlanCode k (i-k) (j-k) :=
    (h'i ▸ h'j ▸ degreeGatePhysicalForkCode (C.φ 0,C.φ 1) V' W' k hk)
  refine ⟨q,hq,i,hi,j,hj,k,le_min hki hkj,D,x,s,I,?_,hX,hXN,?_,?_,?_⟩
  · change s=k+(V'.length-k)+(W'.length-k) at hS
    rwa [h'i,h'j] at hS
  · have hEq : degreeGateForkPlan k (i-k) (j-k) D =
        degreeGateForkPlan k (V'.length-k) (W'.length-k)
          (degreeGatePhysicalForkCode (C.φ 0,C.φ 1) V' W' k hk) := by
      dsimp [D]
      subst i j
      rfl
    rw [hEq]
    exact hOutside
  · have hEq : degreeGateForkPlan k (i-k) (j-k) D =
        degreeGateForkPlan k (V'.length-k) (W'.length-k)
          (degreeGatePhysicalForkCode (C.φ 0,C.φ 1) V' W' k hk) := by
      dsimp [D]
      subst i j
      rfl
    rw [hEq]
    exact hMem
  · rw [hImage]
    exact hOld'

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
