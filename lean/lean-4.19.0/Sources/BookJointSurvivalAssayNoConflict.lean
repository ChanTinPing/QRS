module

public import BookJointSurvivalPortPropagation
@[expose] public section

/-! Joint no-conflict for native cutoff checks plus untouched seeds.
Both mechanisms are used: different focuses cannot read a common
admitted type, and a single focus has only one logical owner. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual

variable {O C : Type*} {g : Graph} {os : List Offer}
variable (P : Presentation O C g os)

theorem native_focus_type_contact_unique {m : ℕ} (L : BirthLog m) (offers : Finset Offer)
    {c d : C} {o p : O} (ho : o ∈ P.catalog c) (hp : p ∈ P.catalog d)
    (hCo : NativeFocus P L offers c) (hDo : NativeFocus P L offers d)
    (hType : P.kind o = P.kind p)
    (hAd : P.kind p ∈ offers → L.asEnrollment.admitted (P.kind p))
    (hP : P.kind p ∈ offers)
    {e f : Edge} (he : e ∈ (P.data c).focus) (hf : f ∈ (P.data d).focus)
    (heT : e ∈ faceEdges (P.kind o)) (hfT : f ∈ faceEdges (P.kind p)) :
    e = f := by
  have hB : L.asEnrollment.birthFace (P.kind p) := by
    by_contra hn
    have hK := exceptional_ordinary_contact_marked hP (hAd hP) hn hfT (hDo f hf).1
    exact (hDo f hf).2.1 (Finset.mem_union_left _ hK)
  obtain ⟨i,hi⟩ := L.birthFace_index hB
  have hPivot (c' : C) (o' : O) (ho' : o' ∈ P.catalog c')
      (hc' : NativeFocus P L offers c') (hh : P.kind o' = P.kind p)
      (e' : Edge) (he' : e' ∈ (P.data c').focus)
      (heT' : e' ∈ faceEdges (P.kind p)) :
      e' = edge (L.parent i false) (L.parent i true) := by
    have hg := L.birthFace_edges i hi
    rw [hg] at heT'
    simp only [Finset.mem_insert,Finset.mem_singleton] at heT'
    have hNo (b : Bool) (heEq : e' = L.bornEdge i b) : False := by
      obtain ⟨T,hParent,hOwn⟩ := (hc' e' he').2.2 (heEq ▸ L.bornEdge_not_seed i b)
      have hEq := L.ownsType_unique hOwn ⟨i,b,heEq,hi⟩
      exact (P.sound c' o' ho').2.1 (hh.trans hEq.symm ▸ hParent.symm)
    rcases heT' with h | h | h
    · exact h
    · exact (hNo false h).elim
    · exact (hNo true h).elim
  exact (hPivot c o ho hCo hType e he (hType ▸ heT)).trans (hPivot d p hp hDo rfl f hf hfT).symm

/-- Concrete support and birth typing of a completed local cutoff assay.
The global chronology is used only to check physical catalog support. -/
structure AssayEvidence {m : ℕ} (L : BirthLog m) (offers : Finset Offer) (marks : Finset Edge)
    (full : List (Action C O)) where
  root : C
  port : PortSpec L marks
  focusEq : (P.data root).focus = port.focus
  block : List (Action C O)
  inFull : block ⊆ full
  nativeRead : ∀ c o, Action.read c o ∈ block → NativeFocus P L offers c
  isRootOrOutside : ∀ c o, Action.read c o ∈ block →
    c = root ∨ OutsideCaller P L (L.asResourceForest.retain marks) c
  belongsPort : ∀ c o, Action.read c o ∈ block → PortSupported P port c
  withinOwner : ∀ c o d p, Action.read c o ∈ block → Action.read d p ∈ block →
    ∀ e ∈ (P.data c).focus, e ∈ (P.data d).focus → c = d

theorem no_repeat_between_or_within_assays {m : ℕ} (L : BirthLog m) (offers : Finset Offer)
    (marks : Finset Edge) {J : Type*} {full : List (Action C O)} {seen : Finset ℕ}
    (h : Chronology P seen full)
    (hLevel : L.enrolled = advance P seen full)
    (hHost : ∀ T ∈ os, faceEdges T ⊆ L.host)
    (hEnabled : ∀ T ∈ os, enabled L.seed T = true)
    (hOffer : ∀ T ∈ os, T ∈ offers)
    (hSlot : ∀ c o p, o ∈ P.catalog c → p ∈ P.catalog c → P.kind o = P.kind p → o = p)
    (A : J → AssayEvidence P L offers marks full)
    (hDis : ∀ j k, j ≠ k → Disjoint (A j).port.focus (A k).port.focus) :
    ∀ j k c o d p, Action.read c o ∈ (A j).block → Action.read d p ∈ (A k).block →
      P.kind o = P.kind p → j = k ∧ o = p := by
  intro j k c o d p hoc hpd hKind
  have hco := h.read_focus_known_at_end P ((A j).inFull hoc)
  have hdp := h.read_focus_known_at_end P ((A k).inFull hpd)
  obtain ⟨e,he,heT⟩ := (P.sound c o hco.1).2.2
  obtain ⟨f,hf,hfT⟩ := (P.sound d p hdp.1).2.2
  have hFull := (P.sound d p hdp.1).1
  classical
  have hw : e = f := by
    by_contra hNe
    have h1 := hco.2 e he
    have h2 := hdp.2 f hf
    have hAll := two_focus_resources_enroll_face (hKind ▸ mem_faceEdges.mpr heT)
      (mem_faceEdges.mpr hfT) hNe h1.1 h1.2 h2.1 h2.2
    have hAd : L.asEnrollment.admitted (P.kind p) := ⟨L.known_face_registered _
      (hHost _ hFull) (hLevel.symm ▸ hAll),hEnabled _ hFull⟩
    exact hNe (native_focus_type_contact_unique P L offers hco.1 hdp.1
      ((A j).nativeRead c o hoc) ((A k).nativeRead d p hpd) hKind (fun _ => hAd)
      (hOffer _ hFull) he hf (mem_faceEdges.mpr heT) (mem_faceEdges.mpr hfT))
  subst f
  have hjk : j = k := by
    by_contra hNe
    by_cases hR : e ∈ L.asResourceForest.retain marks
    · have hj : c = (A j).root := ((A j).isRootOrOutside c o hoc).resolve_right
        (fun hh => (hh e he).2 hR)
      have hk : d = (A k).root := ((A k).isRootOrOutside d p hpd).resolve_right
        (fun hh => (hh e hf).2 hR)
      rw [hj,(A j).focusEq] at he
      rw [hk,(A k).focusEq] at hf
      exact Finset.disjoint_left.mp (hDis j k hNe) he hf
    · have hj := (A j).belongsPort c o hoc e he hR
      have hk := (A k).belongsPort d p hpd e hf hR
      exact Set.disjoint_left.mp ((A j).port.outside_footprints_disjoint (A k).port (hDis j k hNe)) hj hk
  subst k
  have hcd := (A j).withinOwner c o d p hoc hpd e he hf
  subst d
  exact ⟨rfl,hSlot c o p hco.1 hdp.1 hKind⟩

end JSP960.BookJointSurvival.Timeline
