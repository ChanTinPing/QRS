module

public import CriticalQueryOrderedIntegerDecode
@[expose] public section

/-! The actual child ordering makes the exploration forest a
deterministic function of the count list when vertices are numbered
by discovery. Host labels are filled into that fixed forest during
the physical ordered lift. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable FIFO
noncomputable section
variable {V : Type*} [DecidableEq V]

structure AbstractOrdinalFIFO where
  known : ℕ
  queue : List ℕ
  parent : ℕ→Option ℕ

def appendOrdinalParent (p : ℕ→Option ℕ) (b k : ℕ) (a : Option ℕ) (i : ℕ) :=
  if b ≤ i ∧ i < b+k then a else p i

def ordinalStep {W : ℕ} (T : AbstractOrdinalFIFO) : IntegerAction W→AbstractOrdinalFIFO
  | none => ⟨T.known+1,[T.known],appendOrdinalParent T.parent T.known 1 none⟩
  | some k =>
    ⟨T.known+k.val,T.queue.tail++List.range' T.known k.val,
      appendOrdinalParent T.parent T.known k.val T.queue.head?⟩

def ordinalFromCounts {W : ℕ} : List (IntegerAction W)→AbstractOrdinalFIFO
  | [] => ⟨0,[],fun _=>none⟩
  | x::ys => ordinalStep (ordinalFromCounts ys) x

def ordinalInvariant (T : AbstractOrdinalFIFO) : Prop :=
  (∀ i ∈ T.queue, i < T.known) ∧ (∀ i j, T.parent i = some j → j < i)

theorem ordinal_step_invariant {W : ℕ} (T : AbstractOrdinalFIFO) (a : IntegerAction W)
    (hT : ordinalInvariant T) : ordinalInvariant (ordinalStep T a) := by
  cases a with
  | none =>
    refine ⟨?_,?_⟩
    · simp [ordinalStep]
    · intro i j
      change (if T.known≤ i ∧ i < T.known+1 then (none : Option ℕ) else T.parent i) = some j → j < i
      by_cases h : T.known≤ i ∧ i < T.known+1
      · simp [h]
      · rw [ite_eq_right h]
        exact hT.2 i j
  | some k =>
    refine ⟨?_,?_⟩
    · intro i hi
      change i∈T.queue.tail++List.range' T.known k.val at hi
      change i<T.known+k.val
      rcases List.mem_append.mp hi with h|h
      · exact (hT.1 i (List.mem_of_mem_tail h)).trans_le (Nat.le_add_right _ _)
      · exact (List.mem_range'_1.mp h).2
    · intro i j
      change (if T.known≤ i ∧ i < T.known+k.val then T.queue.head? else T.parent i) = some j → j < i
      by_cases h : T.known≤ i ∧ i < T.known+k.val
      · rw [ite_eq_left h]
        intro hJ
        obtain ⟨zs,hz⟩:=List.head?_eq_some_iff.mp hJ
        have hJ' : j∈T.queue := by rw [hz]; simp
        exact (hT.1 j hJ').trans_le h.1
      · rw [ite_eq_right h]
        exact hT.2 i j

theorem ordinal_from_counts_invariant {W : ℕ} (h : List (IntegerAction W)) :
    ordinalInvariant (ordinalFromCounts h) := by
  induction h with
  | nil => simp [ordinalFromCounts,ordinalInvariant]
  | cons x xs ih => exact ordinal_step_invariant _ _ ih

omit [DecidableEq V] in
theorem indexed_appended_births (before born : List V) (d : V) :
    (List.range' before.length born.length).map (fun i=>(before++born).getD i d)=born := by
  apply List.ext_getElem
  · simp
  · intro i hL hR
    rw [List.getElem_map,List.getElem_range'_1]
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
    simp [List.getElem?_eq_getElem hR]

omit [DecidableEq V] in
theorem old_ordinal_labels_do_not_move (indices : List ℕ) (before born : List V) (d : V)
    (hi : ∀ i∈indices,i<before.length) :
    indices.map (fun i=>(before++born).getD i d)=indices.map (fun i=>before.getD i d) := by
  apply List.map_congr_left
  intro i hI
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left (hi i hI)]

theorem ordinal_actual_fifo_step {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {U F : LiveState V} (o : Observation V)
    (hStep : TrueBFSStep G S U o F) {W : ℕ}
    (a : IntegerAction W) (B : AbstractOrdinalFIFO) (d : V) (before : List V)
    (hSize : B.known=before.length) (hInv : ordinalInvariant B)
    (hActive : B.queue.map (fun i=>before.getD i d)=active U.queue)
    (hTag : match o with
      | .batch _ H => ∃ m : Fin (W+3),a=some m ∧ m.val=H.card
      | .restart _ => a=none) :
    ∃ born : List V, born.Nodup ∧ born.toFinset=observationBirth o ∧
      (ordinalStep B a).known=(before++born).length ∧
      (ordinalStep B a).queue.map (fun i=>(before++born).getD i d)=active F.queue := by
  obtain ⟨born,hn,he,hWidth,_⟩ := hStep.birth_layout G S
  refine ⟨born,hn,he,?_,?_⟩
  · have hbl : born.length=(observationBirth o).card := by
      rw [←he,List.toFinset_card_of_nodup hn]
    cases hStep with
    | pop x old hX zs hZ hSame =>
      obtain ⟨m,ha,hM⟩ := hTag
      simp only [ha,ordinalStep,List.length_append,hSize,hM,hbl,observationBirth]
    | restart x hX hY hZ =>
      simp only [hTag,ordinalStep,List.length_append,hSize,hbl,observationBirth,card_singleton]
  · cases hStep with
    | pop x old hX zs hZ hSame =>
      obtain ⟨m,ha,hM⟩ := hTag
      have hM' : m.val=born.length := by
        rw [←List.toFinset_card_of_nodup hn,he,hM]
        rfl
      simp only [ha,ordinalStep,List.map_append,hSize,hM']
      rw [old_ordinal_labels_do_not_move B.queue.tail before born d
          (fun i hi=>by rw [←hSize]; exact hInv.1 i (List.mem_of_mem_tail hi)),indexed_appended_births]
      rw [List.map_tail,hActive,hWidth]
    | restart x hX hY hZ =>
      have he' : born=[x] := by
        have hS : born.toFinset={x} := he
        have hL : born.length=1 := by
          rw [←List.toFinset_card_of_nodup hn,hS,card_singleton]
        obtain ⟨w,hw⟩ := List.length_eq_one_iff.mp hL
        have hex : w=x := by
          rw [hw] at hS
          simpa using hS
        rwa [hex] at hw
      have ha : a=none := hTag
      simp only [ha,ordinalStep,List.map_singleton,hSize]
      rw [he',List.getD_eq_getElem?_getD,List.getElem?_append_right le_rfl,Nat.sub_self]
      simp [actualRestart,afterRestart,active]

#print axioms ordinal_from_counts_invariant
#print axioms ordinal_actual_fifo_step
end
end JSP960.CriticalQuery.FixedSample

