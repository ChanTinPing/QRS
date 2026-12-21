module

public import CriticalQueryActualLateReferenceOrdinalLabels
public import CriticalQueryActualLateMarkDecodeGeometry
public import CriticalQueryActualLateReferenceMacroObservable
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
noncomputable section
variable {V : Type*} [DecidableEq V]

def refMacroSlotSet (R : Finset V) (W : ℕ) (x : Finset V→Bool) (j : ℕ) :
    Finset (Fin (W+3)×Fin R.card) :=
  let C := physicalReferenceCountStep R W
  lateOrdinalSurplusMask R.card 0 0 (referenceGraphHistory C j x) (C j x)

def refMacroSlotPair (R : Finset V) (W : ℕ) (d : V) (x : Finset V→Bool)
    (j : ℕ) (slot : Fin (W+3)×Fin R.card) : Finset V :=
  {(refMacroBirth R x j).getD slot.1.val d,(refMacroDiscovered R x j).getD slot.2.val d}

theorem ref_macro_pop_count (R : Finset V) (W : ℕ) (x : Finset V→Bool) (i : ℕ)
    (hi : i≤R.card) :
    ordinalPopCount (referenceGraphHistory (physicalReferenceCountStep R W) i x)=
      (referenceActionState R (fun _=>True) x i).processed.card := by
  induction i with
  | zero => rfl
  | succ i ih =>
    let s := referenceActionState R (fun _=>True) x i
    have hh := (ref_macro_row_decomposition R x i (Nat.lt_of_succ_le hi)).2.2.2.2
    change (referenceActionState R (fun _=>True) x (i+1)).processed.card=
      s.processed.card+(if s.queue=[] then 0 else 1) at hh
    change ordinalPopCount (physicalReferenceIntegerCount R W s x::
      referenceGraphHistory (physicalReferenceCountStep R W) i x)=_
    rw [hh]
    cases hQ : s.queue with
    | nil => simp [physicalReferenceIntegerCount,hQ,ordinalPopCount,ih (i.le_succ.trans hi),s]
    | cons v L => simp [physicalReferenceIntegerCount,hQ,ordinalPopCount,ih (i.le_succ.trans hi),s]

theorem ref_macro_row_nonroot_size (R : Finset V) (W : ℕ) (hW : R.card≤W+2)
    (x : Finset V→Bool) (i : ℕ) (hi : i<R.card)
    (m : Fin (W+3)) (hm : physicalReferenceCountStep R W i x=some m) :
    let s := referenceActionState R (fun _=>True) x i
    (refMacroBirth R x i).length=m.val ∧ s.queue≠[] := by
  let s := referenceActionState R (fun _=>True) x i
  let t := referenceActionState R (fun _=>True) x (i+1)
  let b := refMacroBirth R x i
  change physicalReferenceIntegerCount R W s x=some m at hm
  cases hQ : s.queue with
  | nil => simp [physicalReferenceIntegerCount,hQ] at hm
  | cons v L =>
    have hC := referenceActionState_clean R (fun _=>True) x i
    have hP := (ordinary_reference_processed_le_actions R x i).trans_lt hi
    have hBirth := (referenceAction_pop_exact_birth_set R (fun _=>True) x i ⟨True.intro,hP⟩ v L hQ).1
    have hG := (ref_macro_row_decomposition R x i hi).2.1
    change t.found\s.found=(R\s.found).filter (fun u=>x {v,u}=true) at hBirth
    change t.found=s.found∪b.toFinset at hG
    change b.length=m.val ∧ s.queue≠[]
    rw [hQ]
    constructor
    · have hLength : b.length=((R\s.found).filter (fun u=>x {v,u}=true)).card := by
        rw [←hBirth,←List.toFinset_card_of_nodup (ref_macro_row_decomposition R x i hi).2.2.1,hG]
        congr 1
        ext z
        simp only [mem_sdiff,mem_union]
        have hd := (ref_macro_row_decomposition R x i hi).2.2.2.1
        constructor
        · intro hz
          exact ⟨Or.inr hz,fun he=>disjoint_left.mp hd he hz⟩
        · intro hz
          exact hz.1.resolve_left hz.2
      change (s.queue.head?.map (fun v=>⟨min (W+2) ((R\s.found).filter (fun u=>x {v,u}=true)).card,
        (min_le_left _ _).trans_lt (Nat.lt_succ_self _)⟩))=some m at hm
      rw [hQ,List.head?_cons] at hm
      have hh := congrArg Fin.val (Option.some.inj hm)
      change min (W+2) ((R\s.found).filter (fun u=>x {v,u}=true)).card=m.val at hh
      exact hLength.trans ((min_eq_right ((card_le_card (filter_subset ..)).trans ((card_le_card sdiff_subset).trans hW))).symm.trans hh)
    · simp

theorem ref_macro_slot_geometry (R : Finset V) (W : ℕ) (hW : R.card≤W+2)
    (x : Finset V→Bool) (d : V) (i : ℕ) (hi : i<R.card)
    (u : Fin (W+3)×Fin R.card) (hu : u∈refMacroSlotSet R W x i) :
    let s := referenceActionState R (fun _=>True) x i
    let t := referenceActionState R (fun _=>True) x (i+1)
    let a := refMacroDiscovered R x i
    let b := refMacroBirth R x i
    let ex := b.getD u.1.val d
    let old := a.getD u.2.val d
    u.1.val<b.length ∧ u.2.val<a.length ∧ ex∉s.found ∧ old∈s.queue.tail ∧
      ex∈t.found ∧ old∈s.found := by
  let s := referenceActionState R (fun _=>True) x i
  let t := referenceActionState R (fun _=>True) x (i+1)
  let a := refMacroDiscovered R x i
  let b := refMacroBirth R x i
  let C := physicalReferenceCountStep R W
  let H := referenceGraphHistory C i x
  let F := ordinalFromCounts H
  let p := s.processed.card
  let ex := b.getD u.1.val d
  let old := a.getD u.2.val d
  have hAlign := ref_macro_discovered_aligned R x i hi.le
  change a.Nodup ∧ a.toFinset=s.found ∧ s.queue=a.drop p at hAlign
  have hStep := ref_macro_row_decomposition R x i hi
  have ha : a.length=F.known := by
    have he := (ordinary_reference_count_state_aligned R x W i hW hi.le).2
    change s.found.card=F.known at he
    rw [←he,←hAlign.2.1,List.toFinset_card_of_nodup hAlign.1]
  have hp : ordinalPopCount H=p := ref_macro_pop_count R W x i hi.le
  change u∈lateOrdinalSurplusMask R.card 0 0 H (C i x) at hu
  cases hm : C i x with
  | none => simp only [hm,lateOrdinalSurplusMask,not_mem_empty] at hu
  | some m =>
    simp only [hm,lateOrdinalSurplusMask,Nat.zero_le,if_true] at hu
    obtain ⟨h1,h2⟩:=mem_product.mp hu
    obtain ⟨_,hPQ,hUF,_⟩:=show u.2∈(univ : Finset (Fin R.card)) ∧
        ordinalPopCount H<u.2.val ∧ u.2.val<F.known ∧ _ from mem_filter.mp h2
    have h1b : u.1.val<b.length := by
      rw [(ref_macro_row_nonroot_size R W hW x i hi m hm).1]
      exact (show u.1<m from mem_Iio.mp h1)
    have h2a : u.2.val<a.length := by rwa [ha]
    have hp2 : p<u.2.val := hp ▸ hPQ
    have hEx : ex∈b.toFinset := by
      change b.getD u.1.val d∈b.toFinset
      rw [List.mem_toFinset,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h1b,Option.getD_some]
      exact List.getElem_mem h1b
    have hOld : old∈a.toFinset := by
      change a.getD u.2.val d∈a.toFinset
      rw [List.mem_toFinset,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h2a,Option.getD_some]
      exact List.getElem_mem h2a
    refine ⟨h1b,h2a,fun hz=>disjoint_left.mp hStep.2.2.2.1 hz hEx,?_,?_,?_⟩
    · change a.getD u.2.val d∈s.queue.tail
      have ht (L : List V) : L.tail=L.drop 1 := by cases L <;> rfl
      rw [hAlign.2.2,ht,List.drop_drop]
      have hh : u.2.val=(p+1)+(u.2.val-(p+1)) := by omega
      have hx : u.2.val-(p+1)<(a.drop (p+1)).length := by rw [List.length_drop]; omega
      have hh' : (a.drop (p+1))[u.2.val-(p+1)]'hx∈a.drop (p+1) := List.getElem_mem hx
      rw [List.getElem_drop] at hh'
      have hidx : p+1+(u.2.val-(p+1))<a.length := hh ▸ h2a
      have hGet : a[p+1+(u.2.val-(p+1))]'hidx=a.getD (p+1+(u.2.val-(p+1))) d := by
        rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx,Option.getD_some]
      rw [hGet,←hh] at hh'
      exact hh' 
    · change ex∈t.found
      rw [hStep.2.1]
      exact mem_union_right _ hEx
    · rwa [←hAlign.2.1]

#print axioms ref_macro_slot_geometry
end
end JSP960.CriticalQuery.FixedSample

