module

public import CriticalQueryActualLateReferenceObservableSlots
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem ref_macro_found_monotone (R : Finset V) (x : Finset V→Bool) (i j : ℕ) (h : i≤j) :
    (referenceActionState R (fun _=>True) x i).found⊆
      (referenceActionState R (fun _=>True) x j).found :=
  reference_fifo_found_time_mono R R.toList (R.card+1) _ _
    (referenceActionTime_mono R (fun _=>True) x h) x

theorem ref_macro_true_slot_unread
    (R : Finset V) (W K : ℕ) (hW : R.card≤W+2) (hK : K≤R.card)
    (x : Finset V→Bool) (d : V) (i : ℕ) (hi : i<K)
    (u : Fin (W+3)×Fin R.card) (hu : u∈refMacroSlotSet R W x i) (b : Bool) :
    (refMacroSlotPair R W d x i u,b)∉refMacroTrace R K x := by
  let s := referenceActionState R (fun _=>True) x i
  let t := referenceActionState R (fun _=>True) x (i+1)
  let e := refMacroSlotPair R W d x i u
  let U := (refMacroBirth R x i).getD u.1.val d
  let V0 := (refMacroDiscovered R x i).getD u.2.val d
  have hG := ref_macro_slot_geometry R W hW x d i (hi.trans_le hK) u hu
  have hU : U∉s.found := hG.2.2.1
  have hV : V0∈s.queue.tail := hG.2.2.2.1
  have hc : RefFIFOBatchClean R s := referenceActionState_clean R (fun _=>True) x i
  have hr := (ordinary_reference_processed_le_actions R x i).trans_lt (hi.trans_le hK)
  cases hq : s.queue with
  | nil => simp only [hq,List.tail_nil,List.not_mem_nil] at hV
  | cons c Q =>
    have hcD : c∈s.found := by rw [hc.all,hq]; simp
    have hcV : c≠V0 := fun he=>(List.nodup_cons.mp (hq ▸ hc.nodup)).1
      (by simpa only [he,hq,List.tail_cons] using hV)
    have hne : c∉e := by
      simp only [e,refMacroSlotPair,mem_insert,mem_singleton,not_or]
      refine ⟨?_,hcV⟩
      intro h
      apply hU
      change c=U at h
      rwa [←h]
    have hBefore : Disjoint e s.processed := by
      apply disjoint_left.mpr
      intro z hz hp
      change z∈({U,V0}:Finset V) at hz
      rcases mem_insert.mp hz with hh|hh
      · subst z
        exact hU (by rw [hc.all]; exact mem_union_left _ hp)
      · have hh' := mem_singleton.mp hh
        subst z
        apply disjoint_left.mp hc.disjoint hp
        rw [List.mem_toFinset]
        exact List.mem_of_mem_tail hV
    have hAfter : e⊆t.found := by
      intro z hz
      change z∈({U,V0}:Finset V) at hz
      rcases mem_insert.mp hz with hh|hh
      · exact hh.symm ▸ hG.2.2.2.2.1
      · exact (mem_singleton.mp hh).symm ▸
          ref_macro_found_monotone R x i (i+1) i.le_succ hG.2.2.2.2.2
    exact reference_birth_pair_unread_by_whole_row R x i (K*(R.card+1)) hr c Q hq e hne b
      hBefore hAfter ((reference_ordinary_wall_clock_le R x (i+1)).trans (Nat.mul_le_mul_right _ hi))

omit [DecidableEq V] in
theorem nodup_getD_inj {L : List V} (hn : L.Nodup) {i j : ℕ} (hi : i<L.length) (hj : j<L.length)
    (d : V) (h : L.getD i d=L.getD j d) : i=j := by
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
    Option.getD_some,Option.getD_some] at h
  exact hn.getElem_inj_iff.mp h

theorem ref_macro_exact_slot_injective
    (R : Finset V) (W K : ℕ) (hW : R.card≤W+2) (hK : K≤R.card)
    (x : Finset V→Bool) (d : V) :
    Function.Injective (fun z : Σ i : Fin K, ↥(refMacroSlotSet R W x i.val)=>
      refMacroSlotPair R W d x z.1.val z.2.val) := by
  intro j k he
  obtain ⟨i,e⟩:=j
  obtain ⟨j,f⟩:=k
  let U := fun (i : Fin K) (e : ↥(refMacroSlotSet R W x i.val))=>(refMacroBirth R x i.val).getD e.val.1.val d
  let O := fun (i : Fin K) (e : ↥(refMacroSlotSet R W x i.val))=>(refMacroDiscovered R x i.val).getD e.val.2.val d
  have hI := ref_macro_slot_geometry R W hW x d i.val (i.isLt.trans_le hK) e.val e.property
  have hJ := ref_macro_slot_geometry R W hW x d j.val (j.isLt.trans_le hK) f.val f.property
  change ({U i e,O i e}:Finset V)={U j f,O j f} at he
  have hBefore (i j : Fin K) (e : ↥(refMacroSlotSet R W x i.val)) (f : ↥(refMacroSlotSet R W x j.val))
      (hLt : i.val<j.val) (hEq : ({U i e,O i e}:Finset V)={U j f,O j f}) : False := by
    have hA := ref_macro_slot_geometry R W hW x d i.val (i.isLt.trans_le hK) e.val e.property
    have hB := ref_macro_slot_geometry R W hW x d j.val (j.isLt.trans_le hK) f.val f.property
    have hU : U i e∈(referenceActionState R (fun _=>True) x (i.val+1)).found := hA.2.2.2.2.1
    have hO : O i e∈(referenceActionState R (fun _=>True) x i.val).found := hA.2.2.2.2.2
    have hjU : U j f∈({U i e,O i e}:Finset V) := hEq.symm ▸ mem_insert_self _ _
    rcases mem_insert.mp hjU with hh|hh
    · apply hB.2.2.1
      change U j f∈_
      rw [hh]
      exact ref_macro_found_monotone R x (i.val+1) j.val hLt hU
    · apply hB.2.2.1
      change U j f∈_
      rw [mem_singleton.mp hh]
      exact ref_macro_found_monotone R x i.val j.val hLt.le hO
  have hij : i.val=j.val := by
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact False.elim (hBefore i j e f h he)
    · exact h
    · exact False.elim (hBefore j i f e h he.symm)
  have hh : i=j := Fin.ext hij
  subst j
  have hu : U i e=U i f := by
    have hm : U i e∈({U i f,O i f}:Finset V) := he ▸ mem_insert_self _ _
    apply (mem_insert.mp hm).resolve_right
    intro h
    apply hI.2.2.1
    change U i e∈_
    rw [mem_singleton.mp h]
    exact hJ.2.2.2.2.2
  have ho : O i e=O i f := by
    have hm : O i e∈({U i f,O i f}:Finset V) := he ▸ mem_insert_of_mem (mem_singleton_self _)
    apply mem_singleton.mp ((mem_insert.mp hm).resolve_left ?_)
    intro h
    apply hJ.2.2.1
    change U i f∈_
    rw [←h]
    exact hI.2.2.2.2.2
  have hBorn := (ref_macro_row_decomposition R x i.val (i.isLt.trans_le hK)).2.2.1
  have hOlder := (ref_macro_discovered_aligned R x i.val (i.isLt.le.trans hK)).1
  have hKey : e=f := Subtype.ext (Prod.ext
    (Fin.ext (nodup_getD_inj hBorn hI.1 hJ.1 d hu))
    (Fin.ext (nodup_getD_inj hOlder hI.2.1 hJ.2.1 d ho)))
  exact congrArg (fun z : ↥(refMacroSlotSet R W x i.val)=>(⟨i,z⟩ : Σ i : Fin K,↥(refMacroSlotSet R W x i.val))) hKey

#print axioms ref_macro_true_slot_unread
#print axioms ref_macro_exact_slot_injective
end
end JSP960.CriticalQuery.FixedSample

