module

public import TrueFourCycleRestoreSparseProduct
public import TrueFourCycleRestorePacketAllEdges
public import TrueFourCycleRestoreLiteralProbeRebase
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.Catalog JSP960.BookPrivateCavity.SameM
open scoped Classical
noncomputable section

def restoreFiveResource {n : ℕ} (v : HigherOffTuple n) (i : RestorePorts) : Edge :=
  match i with
  | .inl i=>nativeRimEdges v.1 v.2.1 v.2.2.1 v.2.2.2 i
  | .inr _=>edge v.1.val v.2.2.1.val

def restoreFiveOrd : RestorePorts ↪ Fin 6 := ⟨fun i=>match i with
  | .inl i=>restoreRimIntoSix i
  | .inr _=>1,by
    intro a b h
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (restoreRimIntoSix.injective h)
      | inr j =>
        cases j
        fin_cases i <;> simp [restoreRimIntoSix] at h
    | inr i =>
      cases i
      cases b with
      | inl j => fin_cases j <;> simp [restoreRimIntoSix] at h
      | inr j => cases j; rfl⟩

theorem restore_five_resource_through_six {n : ℕ} (v : HigherOffTuple n) (j : RestorePorts) :
    higherOffSixEdges v (restoreFiveOrd j)=restoreFiveResource v j := by
  cases j with
  | inl j => exact restore_rim_edge_through_six v j
  | inr j => cases j; rfl

theorem restore_five_resource_injective {n : ℕ} (v : HigherOffTuple n)
    (h : distinctCycle v.1 v.2.1 v.2.2.1 v.2.2.2) :
    Function.Injective (restoreFiveResource v) := by
  intro i j hij
  apply restoreFiveOrd.injective
  apply restore_full_six_edges_injective v h
  simpa only [restore_five_resource_through_six] using hij

theorem restore_five_resource_covers {n : ℕ} (v : HigherOffTuple n) (i : RestorePorts) :
    coversFocus (restoreRimVertices v.1 v.2.1 v.2.2.1 v.2.2.2) {restoreFiveResource v i} := by
  intro e h
  obtain rfl := mem_singleton.mp h
  cases i with
  | inl i => exact restore_rim_endpoints_in_labels v i
  | inr u =>
    cases u
    unfold restoreFiveResource
    rcases le_total v.1.val v.2.2.1.val with h|h
    · rw [edge_of_le h]; simp [restoreRimVertices]
    · rw [edge_comm,edge_of_le h]; simp [restoreRimVertices]

def restoreLiveFive {n : ℕ} (v : HigherOffTuple n) (g : Graph) : Set RestorePorts :=
  {i | restoreFiveResource v i∈g}

theorem restore_real_five_port_pushforward {n J : ℕ} (v : HigherOffTuple n) (g : Graph)
    (hD : distinctCycle v.1 v.2.1 v.2.2.1 v.2.2.2)
    (e : Fin J ↪ HostEdge g)
    (hFull : ∀ a : HostEdge g,
      a.val∈restoreRimSeed g v.1 v.2.1 v.2.2.1 v.2.2.2 ↔ ∃ i,e i=a)
    (ν : Fin J→Measure ℝ) [∀ j,IsProbabilityMeasure (ν j)] :
    let live := restoreLiveFive v g
    ∃ inc : live ↪ Fin J,
      (∀ i,(e (inc i)).val=restoreFiveResource v i.val) ∧
      MeasurePreserving (fun z : Fin J→ℝ => fun i : RestorePorts=>
        restorePhysicalPrivateLife e z (restoreFiveResource v i))
        (Measure.pi ν) (Measure.pi (restoreSparseLaw live inc ν)) := by
  intro live
  have hE (i : live) : ∃ j,e j=⟨restoreFiveResource v i.val,List.mem_toFinset.mpr i.property⟩ := by
    apply (hFull _).mp
    unfold restoreRimSeed JSP960.BookJointSurvival.within
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr i.property,
      restore_five_resource_covers v i.val _ (mem_singleton_self _)⟩
  let inc : live ↪ Fin J := ⟨fun i=>(hE i).choose,fun i j h=>by
    apply Subtype.ext
    apply restore_five_resource_injective v hD
    have hi := congrArg Subtype.val (hE i).choose_spec
    have hj := congrArg Subtype.val (hE j).choose_spec
    exact hi.symm.trans ((congrArg (fun k=>(e k).val) h).trans hj)⟩
  have hPhys (i : live) : (e (inc i)).val=restoreFiveResource v i.val :=
    congrArg Subtype.val (hE i).choose_spec
  refine ⟨inc,hPhys,?_⟩
  have ht : (fun z : Fin J→ℝ=>fun i : RestorePorts=>restorePhysicalPrivateLife e z (restoreFiveResource v i)) =
      restoreSparseRead live inc := by
    funext z i
    by_cases hi : i∈live
    · rw [restoreSparseRead,dite_eq_left hi,←hPhys ⟨i,hi⟩,restore_private_life_live_slot]
    · rw [restoreSparseRead,dite_eq_right hi,restore_private_life_absent e z _ hi]
  rw [ht]
  exact restore_sparse_read_preserving live inc ν

end
end JSP960.TrueFourCycle
