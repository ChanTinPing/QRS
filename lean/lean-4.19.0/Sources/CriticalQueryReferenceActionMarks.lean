module

public import CriticalQueryReferenceActionClock
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem referenceActionTape_refines (R : Finset V) (g : RefFIFOState V→Prop) (a b : ℕ) (hab : a≤b)
    (x y : Finset V→Bool) (h : referenceActionTape R g b x=referenceActionTape R g b y) :
    referenceActionTape R g a x=referenceActionTape R g a y := by
  apply (referenceActionTape_fiber R g a x y).mpr
  exact reference_fifo_tape_truncate_eq R x y _ _ (referenceActionTime_mono R g x hab)
    ((referenceActionTape_fiber R g b x y).mp h)

theorem referenceActionFound_mono (R : Finset V) (g : RefFIFOState V→Prop) (x : Finset V→Bool) :
    Monotone (fun i => (referenceActionState R g x i).found) := by
  intro a b hab
  exact (reference_fifo_found_mono_time R R.toList (R.card+1) x refFIFOStart)
    (referenceActionTime_mono R g x hab)

def referenceActionSupplement (R : Finset V) (g : RefFIFOState V→Prop) (x : Finset V→Bool) :
    ℕ→Finset (Finset V)
  | 0 => ∅
  | i+1 =>
    let before := referenceActionState R g x i
    let after := referenceActionState R g x (i+1)
    referenceActionSupplement R g x i ∪
      referenceStencil (after.found\before.found) before.queue.tail.toFinset

theorem referenceActionSupplement_known (R : Finset V) (g : RefFIFOState V→Prop) (x y : Finset V→Bool)
    (i : ℕ) (h : referenceActionTape R g i x=referenceActionTape R g i y) :
    referenceActionSupplement R g x i=referenceActionSupplement R g y i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have he := referenceActionTape_refines R g i (i+1) (Nat.le_succ i) x y h
    rw [referenceActionSupplement,referenceActionSupplement,ih he,referenceActionState_known R g i x y he,
      referenceActionState_known R g (i+1) x y h]

theorem referenceActionSupplement_internal (R : Finset V) (g : RefFIFOState V→Prop) (x : Finset V→Bool)
    (i : ℕ) : ∀ e∈referenceActionSupplement R g x i,e⊆(referenceActionState R g x i).found := by
  induction i with
  | zero => simp [referenceActionSupplement]
  | succ i ih =>
    intro e he
    let s := referenceActionState R g x i
    let t := referenceActionState R g x (i+1)
    have hM : s.found⊆t.found := referenceActionFound_mono R g x (Nat.le_succ i)
    change e∈referenceActionSupplement R g x i ∪ referenceStencil (t.found\s.found) s.queue.tail.toFinset at he
    change e⊆t.found
    rcases mem_union.mp he with he'|he'
    · exact (ih e he').trans hM
    · obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp he'
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      have hB : b∈s.found := by
        have hs := referenceActionState_clean R g x i
        change RefFIFOBatchClean R s at hs
        rw [hs.all]
        exact mem_union_right _ (List.mem_toFinset.mpr (List.mem_of_mem_tail (List.mem_toFinset.mp hb)))
      exact insert_subset (mem_sdiff.mp ha).1 (singleton_subset_iff.mpr (hM hB))

def referenceActionAugmentedTape (R : Finset V) (g : RefFIFOState V→Prop) (i : ℕ)
    (x : Finset V→Bool) : (ℕ×List (Finset V×Bool))×(Finset V→Option Bool) :=
  (referenceActionTape R g i x, fun e => if e∈referenceActionSupplement R g x i then some (x e) else none)

theorem referenceActionAugmentedTape_fiber (R : Finset V) (g : RefFIFOState V→Prop) (i : ℕ)
    (x y : Finset V→Bool) :
    referenceActionAugmentedTape R g i y=referenceActionAugmentedTape R g i x ↔
      (referenceFullFIFO R).readTrace y (referenceActionTime R g x i) refFIFOStart=
        (referenceFullFIFO R).readTrace x (referenceActionTime R g x i) refFIFOStart ∧
      ∀ e∈referenceActionSupplement R g x i,y e=x e := by
  constructor
  · intro h
    have hT : referenceActionTape R g i y=referenceActionTape R g i x := congrArg Prod.fst h
    have hs := referenceActionSupplement_known R g y x i hT
    refine ⟨((referenceActionTape_fiber R g i x y).mp hT.symm).symm,?_⟩
    intro e he
    have hBit := congrFun (congrArg Prod.snd h) e
    change (if e∈referenceActionSupplement R g y i then some (y e) else none)=
      (if e∈referenceActionSupplement R g x i then some (x e) else none) at hBit
    rw [hs] at hBit
    simpa only [he,ite_true,Option.some.injEq] using hBit
  · rintro ⟨h,he⟩
    have hT := ((referenceActionTape_fiber R g i x y).mpr h.symm).symm
    have hs := referenceActionSupplement_known R g y x i hT
    apply Prod.ext hT
    funext e
    change (if e∈referenceActionSupplement R g y i then some (y e) else none)=
      (if e∈referenceActionSupplement R g x i then some (x e) else none)
    rw [hs]
    by_cases hb : e∈referenceActionSupplement R g x i
    · rw [ite_eq_left hb,ite_eq_left hb,he e hb]
    · simp only [ite_eq_right hb]

end
end JSP960.CriticalQuery.Reference
