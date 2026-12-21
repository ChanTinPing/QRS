module

public import CriticalQueryActualLateLayerOrdinals
public import CriticalQueryActualLateLayerChains
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable FIFO
noncomputable section

def frozenBirthOrdinalDepth {W : ℕ} : List (IntegerAction W)→ℕ→ℕ
  | [],_ => 0
  | a::h,i =>
    let C := layerOrdinalFromCounts h
    if i<C.known then frozenBirthOrdinalDepth h i else
      match a with
      | none => 0
      | some _ => C.queue.generation+1

theorem frozen_birth_depth_old {W : ℕ} (h : List (IntegerAction W))
    (a : IntegerAction W) (i : ℕ) (hi : i<(layerOrdinalFromCounts h).known) :
    frozenBirthOrdinalDepth (a::h) i=frozenBirthOrdinalDepth h i := by
  simp [frozenBirthOrdinalDepth,hi]

def layerDepthOnQueue {W : ℕ} (h : List (IntegerAction W)) : Prop :=
  let C := layerOrdinalFromCounts h
  (∀ x∈C.queue.current,frozenBirthOrdinalDepth h x=C.queue.generation) ∧
    (∀ x∈C.queue.next,frozenBirthOrdinalDepth h x=C.queue.generation+1)

theorem frozen_birth_depth_correct {W : ℕ} (cap : ℕ) (h : List (IntegerAction W))
    (hGood : ordinalCountListGood cap h) :
    OrdinalDepthCorrect (ordinalFromCounts h) (frozenBirthOrdinalDepth h) ∧ layerDepthOnQueue h := by
  induction h with
  | nil =>
    constructor
    · intro x hx
      simp [ordinalFromCounts] at hx
    · simp [layerDepthOnQueue,layerOrdinalFromCounts]
  | cons a h ih =>
    let C := layerOrdinalFromCounts h
    let F := ordinalFromCounts h
    obtain ⟨hD,hQ⟩:=ih hGood.1
    obtain ⟨hK,hA,hE⟩:=layer_ordinal_matches_flat_on_good cap h hGood.1
    have hInv : ordinalInvariant F := ordinal_from_counts_invariant h
    have hf (x : ℕ) (hx : x<F.known) : frozenBirthOrdinalDepth (a::h) x=frozenBirthOrdinalDepth h x :=
      frozen_birth_depth_old h a x (hK ▸ hx)
    have hSeen (L : List ℕ) (hSub : ∀ x∈L,x∈active C.queue) (x : ℕ) (hx : x∈L) :
        x<F.known := hInv.1 _ (hA ▸ hSub x hx)
    have hHere (x : ℕ) (hx : x∈C.queue.current) : x<F.known :=
      hSeen C.queue.current (fun _ z=>List.mem_append_left _ z) x hx
    have hNext (x : ℕ) (hx : x∈C.queue.next) : x<F.known :=
      hSeen C.queue.next (fun _ z=>List.mem_append_right _ z) x hx
    cases a with
    | none =>
      constructor
      · intro i hi
        by_cases hI : i<F.known
        · have hOld := hD i hI
          rw [show (ordinalFromCounts (none::h)).parent i=F.parent i from
            ordinal_parent_of_old_position_unchanged F none i hI]
          cases hP : F.parent i with
          | none =>
            rw [hP] at hOld
            exact (hf i hI).trans hOld
          | some j =>
            rw [hP] at hOld
            have hDepth : j<F.known := hOld.1.trans hI
            refine ⟨hOld.1,?_⟩
            rw [hf i hI,hf j hDepth]
            exact hOld.2
        · have he : i=F.known := by
            change i<F.known+1 at hi
            omega
          subst i
          have hp : (ordinalFromCounts (none::h)).parent F.known=none := by
            change appendOrdinalParent F.parent F.known 1 none F.known=none
            rw [appendOrdinalParent,if_pos ⟨le_rfl,Nat.lt_succ_self _⟩]
          rw [hp]
          have hCF : (layerOrdinalFromCounts h).known=F.known := hK
          simp only [frozenBirthOrdinalDepth,hCF,lt_irrefl,if_false]
      · have hEq : frozenBirthOrdinalDepth (none::h) C.known=0 := by
          simp [frozenBirthOrdinalDepth,C]
        simpa [layerDepthOnQueue,layerOrdinalFromCounts,layerOrdinalStep,afterRestart,C] using hEq
    | some k =>
      have hNot : C.queue.current≠[] := by
        intro he
        have hh : active C.queue=F.queue := hA
        rw [(layer_ordinal_empty_iff C).mpr ⟨he,hE he⟩] at hh
        exact hGood.2.1 hh.symm
      obtain ⟨a,as,hNow⟩:=List.exists_cons_of_ne_nil hNot
      have hFh : F.queue.head?=some a := by
        have hh : active C.queue=F.queue := hA
        rw [←hh,active,hNow,List.cons_append,List.head?_cons]
      have ha : a∈C.queue.current := by simp [hNow]
      have hdA : frozenBirthOrdinalDepth h a=C.queue.generation := hQ.1 a ha
      have hNew (x : ℕ) (hx : C.known≤x) :
          frozenBirthOrdinalDepth (some k::h) x=C.queue.generation+1 := by
        simp [frozenBirthOrdinalDepth,C,not_lt_of_ge hx]
      constructor
      · intro i hi
        by_cases hI : i<F.known
        · have hOld := hD i hI
          rw [show (ordinalFromCounts (some k::h)).parent i=F.parent i from
            ordinal_parent_of_old_position_unchanged F (some k) i hI]
          cases hP : F.parent i with
          | none =>
            rw [hP] at hOld
            exact (hf i hI).trans hOld
          | some j =>
            rw [hP] at hOld
            have hDepth : j<F.known := hOld.1.trans hI
            refine ⟨hOld.1,?_⟩
            rw [hf i hI,hf j hDepth]
            exact hOld.2
        · change i<F.known+k.val at hi
          have hRange : F.known ≤ i ∧ i < F.known+k.val := ⟨le_of_not_gt hI,hi⟩
          have hP : (ordinalFromCounts (some k::h)).parent i=some a := by
            change appendOrdinalParent F.parent F.known k.val F.queue.head? i=some a
            unfold appendOrdinalParent
            rw [if_pos hRange,hFh]
          rw [hP]
          refine ⟨(hHere a ha).trans_le hRange.1,?_⟩
          rw [hNew i (hK.symm ▸ hRange.1),hf a (hHere a ha),hdA]
      · have hBorn (x : ℕ) (hx : x∈List.range' C.known k.val) :
          frozenBirthOrdinalDepth (some k::h) x=C.queue.generation+1 :=
            hNew x (List.mem_range'_1.mp hx).1
        have hOldNow (x : ℕ) (hx : x∈C.queue.current) :
            frozenBirthOrdinalDepth (some k::h) x=C.queue.generation :=
          (hf x (hHere x hx)).trans (hQ.1 x hx)
        have hChildren (x : ℕ) (hx : x∈C.queue.next++List.range' C.known k.val) :
            frozenBirthOrdinalDepth (some k::h) x=C.queue.generation+1 := by
          rcases List.mem_append.mp hx with hx|hx
          · exact (hf x (hNext x hx)).trans (hQ.2 x hx)
          · exact hBorn x hx
        change (∀ x∈(afterPop C.queue (List.range' C.known k.val)).current,
          frozenBirthOrdinalDepth (some k::h) x=(afterPop C.queue (List.range' C.known k.val)).generation) ∧
            (∀ x∈(afterPop C.queue (List.range' C.known k.val)).next,
              frozenBirthOrdinalDepth (some k::h) x=(afterPop C.queue (List.range' C.known k.val)).generation+1)
        cases as with
        | nil =>
          simp only [afterPop,hNow,List.isEmpty_nil,if_true,List.not_mem_nil,false_implies,and_true]
          exact ⟨hChildren,fun _=>True.intro⟩
        | cons y ys =>
          simp only [afterPop,hNow,List.isEmpty_cons,if_false]
          exact ⟨fun x hx=>hOldNow x (hNow.symm ▸ List.mem_cons_of_mem _ hx),hChildren⟩

#print axioms frozen_birth_depth_correct
end
end JSP960.CriticalQuery.FixedSample
