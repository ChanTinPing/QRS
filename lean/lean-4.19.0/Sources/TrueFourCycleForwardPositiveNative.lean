module

public import TrueFourCycleForwardRepairBoundary
public import TrueFourCycleForwardPivotGate
@[expose] public section

/-! An untainted positive-extra assay has the same exact native
orientation as in the clean case. Only this assay is certified; the
global chronological record is not truncated, and the original
switched type may still be in the host catalogue. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
variable {O C : Type*} {g : Graph} {os : List Offer}

theorem forward_positive_native_certificate
    (P : Presentation O C g os) {m : ℕ} (L : BirthLog m)
    (base marks : Finset Edge) (offerSet : Finset Offer)
    (hNodes : base⊆L.asResourceForest.nodes)
    (hGap : ∀ e∈base,∀ p,L.resourceParent e=some p → p∉base → p∈marks)
    (hMark : L.repairMarks offerSet⊆L.asResourceForest.retain marks)
    (hSeed : L.seed⊆base)
    (root : C) (hRoot : (P.data root).focus⊆base)
    (hRootNative : NativeFocus P L offerSet root)
    (hRootOff : ∀ e∈(P.data root).focus,e∉L.seed)
    {xs full : List (Action C O)} {seen : Finset ℕ}
    (hc : Causal P.next ({root},∅) xs)
    (hFull : Chronology P seen full) (hSub : xs⊆full)
    (hLevel : L.enrolled=advance P seen full)
    (hHost : ∀ T∈os,faceEdges T⊆L.host)
    (hOffer : ∀ T∈os,T∈offerSet)
    (hDisabled : ∀ T∈os,enabled L.seed T=false → faceEdges T⊆L.seed)
    (hNoBase : ∀ o,Action.invoke root o∈xs → ∀ j : Fin m,
      faceVerts (P.kind o)=L.birthVertices j →
      edge (L.parent j false) (L.parent j true)∈(P.data root).focus →
      ∀ b,L.bornEdge j b∉base)
    (hNoEntry : ∀ x∈forwardRepairBoundary L.asResourceForest base marks,
      ∀ p∈(P.data root).focus,L.resourceParent x≠some p) :
    let core := base∪L.asResourceForest.retain marks
    ForwardEntering P L.asResourceForest xs ∧
    (∀ c o,Action.read c o∈xs → (c=root ∨ OutsideCaller P L core c) ∧
      outsideCanonical P L core c ∧ enabled L.seed (P.kind o)=true) ∧
    (∀ c o,Action.invoke c o∈xs →
      ∃ j : Fin m,faceVerts (P.kind o)=L.birthVertices j ∧
        edge (L.parent j false) (L.parent j true)∈(P.data c).focus ∧
        (P.data (P.next o)).focus={L.bornEdge j false,L.bornEdge j true} ∧
        OutsideCaller P L core (P.next o)) := by
  classical
  intro core
  have hM : L.repairMarks offerSet⊆core := hMark.trans Finset.subset_union_right
  have hClosed : ∀ e∈core,∀ p,L.resourceParent e=some p → p∈core := by
    intro e he p hp
    rcases Finset.mem_union.mp he with hb|hr
    · by_cases hP : p∈base
      · exact Finset.mem_union_left _ hP
      · apply Finset.mem_union_right
        have hNp := L.asResourceForest.closed e (hNodes hb) p hp
        exact Finset.mem_filter.mpr ⟨hNp,p,hGap e hb p hp hP,Relation.ReflTransGen.refl⟩
    · exact Finset.mem_union_right _ (L.asResourceForest.retain_closed _ _ hr _ hp)
  let G (c : C) := (c=root ∨ OutsideCaller P L core c) ∧ outsideCanonical P L core c
  have hGate (c : C) (o : O) (hCat : o∈P.catalog c) (hG : G c) :
      enabled L.seed (P.kind o)=true := by
    obtain ⟨e,he,hF⟩ := (P.sound c o hCat).2.2
    have hOff : e∉L.seed := by
      rcases hG.1 with rfl|hOut
      · exact hRootOff e he
      · exact fun h => (hOut e he).2 (Finset.mem_union_left _ (hSeed h))
    cases h : enabled L.seed (P.kind o)
    · exact (hOff (hDisabled _ (P.sound c o hCat).1 h (mem_faceEdges.mpr hF))).elim
    · rfl
  have hStart : ReadyGood (O:=O) G ({root},∅) := by
    refine ⟨?_,by simp⟩
    intro c hc0
    have hEq : c=root := hc0
    subst c
    exact ⟨Or.inl rfl,fun e he _ _ hOff => (hOff (Finset.mem_union_left _ (hRoot he))).elim⟩
  have hStep (c : C) (o : O) (ho : Action.invoke c o∈xs) (hG : G c) :
      G (P.next o) ∧
      ∃ j : Fin m,faceVerts (P.kind o)=L.birthVertices j ∧
        edge (L.parent j false) (L.parent j true)∈(P.data c).focus ∧
        (P.data (P.next o)).focus={L.bornEdge j false,L.bornEdge j true} ∧
        OutsideCaller P L core (P.next o) := by
    have hReg := hFull.invoked_face_known P (hSub ho)
    have hT := (P.sound c o hReg.1).1
    have hAd : L.asEnrollment.admitted (P.kind o) :=
      ⟨L.known_face_registered _ (hHost _ hT) (hLevel.symm ▸ hReg.2),hGate c o hReg.1 hG⟩
    have hNF : NativeFocus P L offerSet c := by
      rcases hG.1 with rfl|hOut
      · exact hRootNative
      · exact outside_native_focus P L offerSet hM hOut hG.2
    obtain ⟨j,hJ,hPv,hF⟩ := native_unmarked_children P L offerSet hReg.1 (hOffer _ hT) hAd hNF
    have hPairOff (b : Bool) : L.bornEdge j b∉core := by
      intro hu
      have hpar := L.resourceParent_birth j b
      rcases hG.1 with rfl|hOut
      · have hn := hNoBase o ho j hJ hPv b
        have hR := (Finset.mem_union.mp hu).resolve_left hn
        have hB := (mem_forwardRepairBoundary L.asResourceForest base marks _).mpr
          ⟨hR,hn,_,hRoot hPv,hpar⟩
        exact hNoEntry _ hB _ hPv hpar
      · exact (hOut _ hPv).2 (hClosed _ hu _ hpar)
    have hO : OutsideCaller P L core (P.next o) := by
      intro e he
      rw [hF] at he
      simp only [Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl|rfl
      · exact ⟨L.bornEdge_ordinary j false,hPairOff false⟩
      · exact ⟨L.bornEdge_ordinary j true,hPairOff true⟩
    exact ⟨⟨Or.inr hO,outsideCanonical_step P L offerSet core hM hClosed hReg.1
      (hOffer _ hT) hAd hG.2⟩,j,hJ,hPv,hF,hO⟩
  have hC := hc.good_callers hStart (fun c o ho hG => (hStep c o ho hG).1)
  have hMv (c : C) (o : O) (ho : Action.invoke c o∈xs) := (hStep c o ho (hC.2 c o ho)).2
  refine ⟨?_,?_,hMv⟩
  · intro c o ho e he
    obtain ⟨j,_,hp,hF,hO⟩ := hMv c o ho
    have heN := L.ordinaryWithin (hO e he).1
    have hP : L.resourceParent e=some (edge (L.parent j false) (L.parent j true)) := by
      rw [hF] at he
      simp only [Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl|rfl
      · exact L.resourceParent_birth j false
      · exact L.resourceParent_birth j true
    exact ⟨_,hp,L.asResourceForest.closed e heN _ hP,heN,hP⟩
  · intro c o ho
    have hG := hC.1 c o ho
    exact ⟨hG.1,hG.2,hGate c o (hFull.read_focus_known_at_end P (hSub ho)).1 hG⟩

theorem fork_assays_eager_type_unique_from_enabled_reads (P : Presentation O C g os)
    {m : ℕ} (L : BirthLog m) (offers : Finset Offer) (core : Finset Edge)
    {J : Type*} {full : List (Action C O)} {seen : Finset ℕ}
    (h : Chronology P seen full) (hLevel : L.enrolled=advance P seen full)
    (hHost : ∀ T∈os,faceEdges T⊆L.host)
    (hOffer : ∀ T∈os,T∈offers)
    (hSlot : ∀ c o p,o∈P.catalog c → p∈P.catalog c → P.kind o=P.kind p → o=p)
    (A : J → ForkAssayEvidence P L offers core full)
    (hEnabled : ∀ j c o,Action.read c o∈(A j).block → enabled L.seed (P.kind o)=true)
    (hDis : ∀ j k,j≠k → Disjoint (P.data (A j).root).focus (P.data (A k).root).focus) :
    ∀ j k c o d p,Action.read c o∈(A j).block → Action.read d p∈(A k).block →
      P.kind o=P.kind p → j=k ∧ o=p := by
  intro j k c o d p hoc hpd hKind
  have hco := h.read_focus_known_at_end P ((A j).inFull hoc)
  have hdp := h.read_focus_known_at_end P ((A k).inFull hpd)
  obtain ⟨e,he,heT⟩ := (P.sound c o hco.1).2.2
  obtain ⟨f,hf,hfT⟩ := (P.sound d p hdp.1).2.2
  have hIn := (P.sound d p hdp.1).1
  classical
  have hw : e=f := by
    by_contra hNe
    have h1 := hco.2 e he
    have h2 := hdp.2 f hf
    have hAll := two_focus_resources_enroll_face (hKind ▸ mem_faceEdges.mpr heT)
      (mem_faceEdges.mpr hfT) hNe h1.1 h1.2 h2.1 h2.2
    have hAd : L.asEnrollment.admitted (P.kind p) :=
      ⟨L.known_face_registered _ (hHost _ hIn) (hLevel.symm ▸ hAll),hEnabled k d p hpd⟩
    exact hNe (native_focus_type_contact_unique P L offers hco.1 hdp.1
      ((A j).nativeRead c o hoc) ((A k).nativeRead d p hpd) hKind (fun _ => hAd)
      (hOffer _ hIn) he hf (mem_faceEdges.mpr heT) (mem_faceEdges.mpr hfT))
  subst f
  have hjk : j=k := by
    by_contra hNe
    by_cases hR : e∈core
    · have hj : c=(A j).root := ((A j).isRootOrOutside c o hoc).resolve_right
        (fun hh => (hh e he).2 hR)
      have hk : d=(A k).root := ((A k).isRootOrOutside d p hpd).resolve_right
        (fun hh => (hh e hf).2 hR)
      exact Finset.disjoint_left.mp (hDis j k hNe) (hj ▸ he) (hk ▸ hf)
    · exact forward_root_footprint_disjoint L core _ _ (hDis j k hNe) e
        ((A j).outsideFootprint c o hoc e he hR) ((A k).outsideFootprint d p hpd e hf hR)
  subst k
  have hcd := (A j).withinOwner c o d p hoc hpd e he hf
  subst d
  exact ⟨rfl,hSlot c o p hco.1 hdp.1 hKind⟩

end
end JSP960.TrueFourCycle
