module

public import TrueFourCycleForwardCoreFootprint
public import BookJointSurvivalAssayEvidence
@[expose] public section

/-! Eager read sets of different forward assays are genuinely disjoint.
Only having distinct invoked clocks would not justify our product law.
A collision either has a common focus (hence one basin and one assay),
or gives two enrolled incident edges and forces a birth conflicting with
the native parent omission. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
variable {O C : Type*} {g : Graph} {os : List Offer}

structure ForkAssayEvidence (P : Presentation O C g os) {m : ℕ} (L : BirthLog m)
    (offers : Finset Offer) (core : Finset Edge) (full : List (Action C O)) where
  root : C
  block : List (Action C O)
  inFull : block⊆full
  nativeRead : ∀ c o,Action.read c o∈block → NativeFocus P L offers c
  isRootOrOutside : ∀ c o,Action.read c o∈block → c=root ∨ OutsideCaller P L core c
  outsideFootprint : ∀ c o,Action.read c o∈block → ∀ e∈(P.data c).focus,e∉core →
    forwardRootFootprint L core (P.data root).focus e
  withinOwner : ∀ c o d p,Action.read c o∈block → Action.read d p∈block →
    ∀ e∈(P.data c).focus,e∈(P.data d).focus → c=d

def ForkAssayEvidence.of_forward (P : Presentation O C g os)
    {m : ℕ} (L : BirthLog m) (offers : Finset Offer) (core : Finset Edge)
    {root : C} {xs full : List (Action C O)} {seen : Finset ℕ}
    (hPath : xs⊆full) (hLocal : Chronology P seen xs) (hc : Causal P.next ({root},∅) xs)
    (hRoot : (P.data root).focus⊆core) (hNative : NativeFocus P L offers root)
    (hMark : L.repairMarks offers⊆core)
    (hOut : ∀ c o,Action.read c o∈xs → outsideCanonical P L core c)
    (hFor : ForwardEntering P L.asResourceForest xs)
    (hRd : ∀ c o,Action.read c o∈xs → c=root ∨ OutsideCaller P L core c)
    (hMoves : ∀ c o,Action.invoke c o∈xs →
      ∃ j : Fin m,faceVerts (P.kind o)=L.birthVertices j ∧
        edge (L.parent j false) (L.parent j true)∈(P.data c).focus ∧
        (P.data (P.next o)).focus={L.bornEdge j false,L.bornEdge j true} ∧
        OutsideCaller P L core (P.next o))
    (base : ℕ) (hBase : ∀ e∈(P.data root).focus,L.resourceRank e=base)
    (hSlot : ∀ c o p,o∈P.catalog c → p∈P.catalog c → P.kind o=P.kind p → o=p) :
    ForkAssayEvidence P L offers core full := by
  refine ⟨root,xs,hPath,?_,hRd,forward_assay_root_footprint P L core root hRoot hc hMoves,?_⟩
  · intro c o ho
    rcases hRd c o ho with rfl|hC
    · exact hNative
    · exact outside_native_focus P L offers hMark hC (hOut c o ho)
  · have hType (c : C) (o : O) (ho : Action.invoke c o∈xs)
        (e : Edge) (he : e∈(P.data (P.next o)).focus) : L.ownsType e (P.kind o) := by
      obtain ⟨j,hJ,_,hF,_⟩ := hMoves c o ho
      rw [hF] at he
      simp only [Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with he|he
      · exact ⟨j,false,he,hJ⟩
      · exact ⟨j,true,he,hJ⟩
    intro c o d p ho hp e he hf
    have hSources := hc.all_caller_sources P
    exact forward_assay_same_focus_same_caller P L.asResourceForest root hLocal hc hFor base hBase hSlot
      (fun c o d p ho hp e he hf => L.ownsType_unique (hType c o ho e he) (hType d p hp e hf))
      e c d (hSources.1 c o ho) (hSources.1 d p hp) he hf

theorem fork_assays_eager_type_unique (P : Presentation O C g os)
    {m : ℕ} (L : BirthLog m) (offers : Finset Offer) (core : Finset Edge)
    {J : Type*} {full : List (Action C O)} {seen : Finset ℕ}
    (h : Chronology P seen full) (hLevel : L.enrolled=advance P seen full)
    (hHost : ∀ T∈os,faceEdges T⊆L.host)
    (hEnabled : ∀ T∈os,enabled L.seed T=true)
    (hOffer : ∀ T∈os,T∈offers)
    (hSlot : ∀ c o p,o∈P.catalog c → p∈P.catalog c → P.kind o=P.kind p → o=p)
    (A : J → ForkAssayEvidence P L offers core full)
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
      ⟨L.known_face_registered _ (hHost _ hIn) (hLevel.symm ▸ hAll),hEnabled _ hIn⟩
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
