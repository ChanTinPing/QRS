module

public import BookJointSurvivalNativeForward
@[expose] public section

/-! Outside branch ports of two eligible assays are disjoint. In the
only apparent cross-case, a native outside sibling is a child of the
other assay's core pivot; the retained sibling is then its unique
selected successor, and that whole birth is excluded at its cutoff. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess

def BirthLog.sameBirth {m : ℕ} (L : BirthLog m) (e f : Edge) : Prop :=
  ∃ i a b, e = L.bornEdge i a ∧ f = L.bornEdge i b

theorem BirthLog.sameBirth_symm {m : ℕ} (L : BirthLog m) {e f : Edge}
    (h : L.sameBirth e f) : L.sameBirth f e := by
  obtain ⟨i,a,b,ha,hb⟩ := h
  exact ⟨i,b,a,hb,ha⟩

theorem BirthLog.sameBirth_parent {m : ℕ} (L : BirthLog m) {e f : Edge}
    (h : L.sameBirth e f) : L.resourceParent e = L.resourceParent f := by
  obtain ⟨i,a,b,rfl,rfl⟩ := h
  exact (L.resourceParent_birth i a).trans (L.resourceParent_birth i b).symm

theorem BirthLog.sameBirth_eq_if_both_parent_none {m : ℕ} (L : BirthLog m)
    {e f : Edge} (h : L.sameBirth e f) : L.resourceParent e ≠ none := by
  obtain ⟨i,a,_,rfl,_⟩ := h
  simp [L.resourceParent_birth i a,BookJointSurvival.BirthLog.bornEdge]

/-- One exact retained assay start. A seed start is an unretained seed;
a native paired start is one retained noncut pivot and its outside
sibling. The unique retained successor at each core focus is charged
to its actual first-birth type and must not be entered in this assay. -/
structure PortSpec {m : ℕ} (L : BirthLog m) (marks : Finset Edge) where
  focus : Finset Edge
  focusWithin : focus ⊆ L.asResourceForest.nodes
  chosen : Edge → Option Edge
  coreChoice : ∀ e ∈ focus, e ∈ L.asResourceForest.retain marks →
    ∃ f ∈ L.asResourceForest.retain marks, L.resourceParent f = some e ∧ chosen e = some f ∧
      ∀ y ∈ L.asResourceForest.retain marks, L.resourceParent y = some e → y = f
  outsideStart : ∀ e ∈ focus, e ∉ L.asResourceForest.retain marks →
    L.resourceParent e = none ∨
      ∃ f ∈ focus, f ∈ L.asResourceForest.retain marks ∧ L.sameBirth e f

noncomputable def PortSpec.ports {m : ℕ} {L : BirthLog m} {marks : Finset Edge}
    (S : PortSpec L marks) : Finset Edge := by
  classical
  exact L.asResourceForest.nodes.filter (fun e =>
    e ∉ L.asResourceForest.retain marks ∧
      (e ∈ S.focus ∨ ∃ p ∈ S.focus, p ∈ L.asResourceForest.retain marks ∧
        L.resourceParent e = some p ∧ (∀ f, S.chosen p = some f → ¬L.sameBirth e f)))

theorem PortSpec.mem_ports_iff {m : ℕ} {L : BirthLog m} {marks : Finset Edge}
    (S : PortSpec L marks) (e : Edge) :
    e ∈ S.ports ↔ e ∈ L.asResourceForest.nodes ∧ e ∉ L.asResourceForest.retain marks ∧
      (e ∈ S.focus ∨ ∃ p ∈ S.focus, p ∈ L.asResourceForest.retain marks ∧
        L.resourceParent e = some p ∧ (∀ f, S.chosen p = some f → ¬L.sameBirth e f)) := by
  classical
  simp [PortSpec.ports]

theorem PortSpec.initialOutside_parent {m : ℕ} {L : BirthLog m} {marks : Finset Edge}
    (S : PortSpec L marks) {e p : Edge} (he : e ∈ S.focus)
    (hOut : e ∉ L.asResourceForest.retain marks) (hP : L.resourceParent e = some p) :
    p ∈ L.asResourceForest.retain marks := by
  rcases S.outsideStart e he hOut with hNone | ⟨f,_,hRet,hSibling⟩
  · simp [hNone] at hP
  · have hEq := L.sameBirth_parent hSibling
    have hPar : L.resourceParent f = some p := hEq.symm.trans hP
    exact L.asResourceForest.retain_closed marks f hRet p hPar

theorem PortSpec.port_is_outsideRoot {m : ℕ} {L : BirthLog m} {marks : Finset Edge}
    (S : PortSpec L marks) {e : Edge} (he : e ∈ S.ports) :
    L.asResourceForest.outsideRoot (L.asResourceForest.retain marks) e := by
  obtain ⟨hn,hOff,hPort⟩ := (S.mem_ports_iff _).mp he
  refine ⟨hn,hOff,?_⟩
  intro p hp
  rcases hPort with he | ⟨y,_,hy,hSy,_⟩
  · exact hp.2.2.2.1 (S.initialOutside_parent he hOff hp.2.2.2.2)
  · have he := Option.some.inj (hp.2.2.2.2.symm.trans hSy)
    exact hp.2.2.2.1 (he.symm ▸ hy)

theorem PortSpec.initial_port_not_other_selected_port
    {m : ℕ} {L : BirthLog m} {marks : Finset Edge}
    (S T : PortSpec L marks) {e p : Edge}
    (he : e ∈ S.focus) (hOut : e ∉ L.asResourceForest.retain marks)
    (hp : p ∈ T.focus) (hCore : p ∈ L.asResourceForest.retain marks)
    (hPar : L.resourceParent e = some p)
    (hExclude : ∀ f, T.chosen p = some f → ¬ L.sameBirth e f) : False := by
  rcases S.outsideStart e he hOut with hNone | ⟨f,_,hRet,hSibling⟩
  · simp [hNone] at hPar
  · have hOwn := (L.sameBirth_parent hSibling).symm.trans hPar
    obtain ⟨y,_,_,hChosen,hOnly⟩ := T.coreChoice p hp hCore
    have hEq := hOnly f hRet hOwn
    exact hExclude y hChosen (hEq ▸ hSibling)

/-- Pairwise disjoint initial physical focuses give pairwise disjoint
outside ancestry entry sets for these native retained assays. -/
theorem PortSpec.ports_disjoint {m : ℕ} {L : BirthLog m} {marks : Finset Edge}
    (S T : PortSpec L marks) (hDis : Disjoint S.focus T.focus) :
    Disjoint S.ports T.ports := by
  apply Finset.disjoint_left.mpr
  intro e hS hT
  obtain ⟨_,hOut,hSP⟩ := (S.mem_ports_iff e).mp hS
  obtain ⟨_,_,hTP⟩ := (T.mem_ports_iff e).mp hT
  rcases hSP with hSF | ⟨p,hp,hpc,hpE,hpX⟩ <;> rcases hTP with hTF | ⟨q,hq,hqc,hqE,hqX⟩
  · exact Finset.disjoint_left.mp hDis hSF hTF
  · exact S.initial_port_not_other_selected_port T hSF hOut hq hqc hqE hqX
  · exact T.initial_port_not_other_selected_port S hTF hOut hp hpc hpE hpX
  · have hEq := Option.some.inj (hpE.symm.trans hqE)
    exact Finset.disjoint_left.mp hDis hp (hEq.symm ▸ hq)

theorem PortSpec.outside_footprints_disjoint {m : ℕ} {L : BirthLog m} {marks : Finset Edge}
    (S T : PortSpec L marks) (hDis : Disjoint S.focus T.focus) :
    Disjoint (L.asResourceForest.callFootprint (L.asResourceForest.retain marks) S.ports)
      (L.asResourceForest.callFootprint (L.asResourceForest.retain marks) T.ports) :=
  L.asResourceForest.disjoint_call_footprints (L.asResourceForest.retain marks) S.ports T.ports
    (fun _ => S.port_is_outsideRoot) (fun _ => T.port_is_outsideRoot) (S.ports_disjoint T hDis)

end JSP960.BookJointSurvival
