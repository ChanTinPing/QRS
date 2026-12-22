module

public import CriticalQueryVisibleFIFO
public import CriticalQueryForcedRootLedger
public import CriticalQueryFIFOCohorts
@[expose] public section

/-!
# Genuine sequential FIFO states for a fixed terminal-host sample
The retained set S is sampled once. A processing step uses exactly the
unseen neighbors in the host. A restart chooses one retained unseen root.
The same U is the residual population in the finite uniform-slice theorem.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO
variable {V : Type*} [DecidableEq V]

structure LiveState (V : Type*) where
  queue : FIFO.Queue V
  processed : Finset V
  unseen : Finset V
  roots : Finset V

def oldActive (T : LiveState V) : Finset V := (active T.queue).toFinset

def initialState (P : Finset V) : LiveState V :=
  ⟨⟨0,[],[]⟩,∅,P,∅⟩

def actualPop (G : SimpleGraph V) [DecidableRel G.Adj] (T : LiveState V)
    (x : V) (newborn : List V) : LiveState V :=
  ⟨afterPop T.queue newborn, insert x T.processed, T.unseen\hostHits G x T.unseen, T.roots⟩

def actualRestart (T : LiveState V) (x : V) : LiveState V :=
  ⟨afterRestart 0 x,T.processed,T.unseen.erase x,insert x T.roots⟩

def liveInvariant (G : SimpleGraph V) (S : Finset V) (T : LiveState V) : Prop :=
  (active T.queue).Nodup ∧ oldActive T ⊆ S ∧
    Disjoint (oldActive T) T.unseen ∧ Disjoint (oldActive T) T.processed ∧
    Disjoint T.processed T.unseen ∧
    S ⊆ T.processed ∪ oldActive T ∪ T.unseen ∧
    NoMissed G T.processed T.unseen S ∧
    (T.queue.current=[] → T.queue.next=[])

theorem initial_invariant (G : SimpleGraph V) (P S : Finset V) (hS : S⊆P) :
    liveInvariant G S (initialState P) := by
  simpa [liveInvariant,initialState,oldActive,NoMissed,active] using hS

theorem restart_invariant (G : SimpleGraph V) (S : Finset V) (T : LiveState V)
    (h : liveInvariant G S T) (hEmpty : active T.queue=[])
    (x : V) (hx : x∈S∩T.unseen) (hxd : x∉T.processed) :
    liveInvariant G S (actualRestart T x) := by
  have hT : oldActive T=∅ := by simp [oldActive,hEmpty]
  obtain ⟨_,_,_,_,hDU,hCover,hMiss,_⟩ := h
  have hOld : oldActive (actualRestart T x)={x} := by
    simp [oldActive,actualRestart,fifo_exact_restart]
  have hCover' : S⊆T.processed ∪ {x} ∪ T.unseen.erase x := by
    intro y hy
    have hh := hCover hy
    rw [hT,union_empty] at hh
    by_cases hxy : y=x
    · simp [hxy]
    · exact mem_union.mpr ((mem_union.mp hh).imp (fun hD => mem_union_left _ hD)
        (fun hu => mem_erase.mpr ⟨hxy,hu⟩))
  refine ⟨by simp [actualRestart,fifo_exact_restart], ?_,?_,?_,?_,?_,
    noMissed_restart G x _ _ _ hMiss,by simp [actualRestart,afterRestart]⟩
  · rw [hOld,singleton_subset_iff]; exact (mem_inter.mp hx).1
  · rw [hOld]
    exact disjoint_singleton_left.mpr (by simp [actualRestart])
  · rw [hOld]
    exact disjoint_singleton_left.mpr hxd
  · exact disjoint_of_subset_right (erase_subset _ _) hDU
  · change S ⊆ T.processed ∪ oldActive (actualRestart T x) ∪ T.unseen.erase x
    rw [hOld]
    exact hCover'

theorem pop_invariant (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (T : LiveState V)
    (h : liveInvariant G S T) (x : V) (rest : List V) (hh : T.queue.current=x::rest)
    (newborn : List V) (hnew : newborn.Nodup)
    (hw : newborn.toFinset=children G x T.unseen S) :
    liveInvariant G S (actualPop G T x newborn) := by
  obtain ⟨hq,hqs,hqu,hqd,hDU,hCover,hMiss,_⟩ := h
  have hq' : active T.queue=x::(rest++T.queue.next) := by simp [active,hh]
  let A := (rest++T.queue.next).toFinset
  let B := newborn.toFinset
  let U' := T.unseen\hostHits G x T.unseen
  have hQ : oldActive T=insert x A := by simp [oldActive,hq',A]
  rw [hq'] at hq
  have hnD := List.nodup_cons.mp hq
  have hPop : active (actualPop G T x newborn).queue=(rest++T.queue.next)++newborn := by
    rw [show (actualPop G T x newborn).queue=afterPop T.queue newborn from rfl,
      fifo_exact_pop T.queue newborn (by simp [hh]),hq']
    rfl
  have hNew : oldActive (actualPop G T x newborn)=A∪B := by simp [oldActive,hPop,A,B]
  have hBU : B⊆T.unseen := by
    rw [show B=_ from hw]
    exact inter_subset_right.trans (filter_subset _ _)
  have hBS : B⊆S := by
    rw [show B=_ from hw]; exact inter_subset_left
  have hAB : Disjoint A B :=
    (disjoint_left.mpr (fun y hy hz => disjoint_left.mp hqu (by rw [hQ]; exact mem_insert_of_mem hy)
      (hBU hz)))
  have hnonU : Disjoint B U' := by
    apply disjoint_left.mpr
    intro y hy hu
    rw [show B=_ from hw] at hy
    exact (mem_sdiff.mp hu).2 ((mem_inter.mp hy).2)
  have hnotD : Disjoint B T.processed := (disjoint_of_subset_right hBU hDU).symm
  have hAQ : A⊆oldActive T := by intro y hy; rw [hQ]; exact mem_insert_of_mem hy
  have hxQ : x∈oldActive T := by rw [hQ]; exact mem_insert_self _ _
  have hxB : x∉B := fun hx => disjoint_left.mp hqu hxQ (hBU hx)
  have hxA : x∉A := fun hx => hnD.1 (List.mem_toFinset.mp hx)
  have hAU : Disjoint A U' := disjoint_of_subset_right sdiff_subset (disjoint_of_subset_left hAQ hqu)
  have hAD : Disjoint A T.processed := disjoint_of_subset_left hAQ hqd
  have hS' : S⊆insert x T.processed ∪ (A∪B) ∪ U' := by
    intro y hys
    have hhS := hCover hys
    rw [hQ] at hhS
    simp only [mem_union,mem_insert] at hhS ⊢
    rcases hhS with (hyD | rfl | hyA) | hyU
    · exact Or.inl (Or.inl (Or.inr hyD))
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inl hyA))
    · by_cases hyN : y∈hostHits G x T.unseen
      · exact Or.inl (Or.inr (Or.inr (show y∈B by rw [show B=_ from hw]; exact mem_inter.mpr ⟨hys,hyN⟩)))
      · exact Or.inr (mem_sdiff.mpr ⟨hyU,hyN⟩)
  refine ⟨?_,?_,?_,?_,?_,?_,noMissed_step G x _ _ _ hMiss,?_⟩
  · rw [hPop,List.nodup_append]
    refine ⟨hnD.2,hnew,?_⟩
    intro y hy z hz heq
    subst z
    exact
      disjoint_left.mp hAB (List.mem_toFinset.mpr hy) (List.mem_toFinset.mpr hz)
  · rw [hNew]
    exact union_subset (hAQ.trans hqs) hBS
  · rw [hNew,disjoint_union_left]
    exact ⟨hAU,hnonU⟩
  · rw [hNew]
    change Disjoint (A∪B) (insert x T.processed)
    rw [disjoint_insert_right,disjoint_union_left]
    exact ⟨by simp [hxA,hxB],hAD,hnotD⟩
  · change Disjoint (insert x T.processed) U'
    rw [disjoint_insert_left]
    exact ⟨fun hu => disjoint_left.mp hqu hxQ (mem_sdiff.mp hu).1,
      disjoint_of_subset_right sdiff_subset hDU⟩
  · change S⊆insert x T.processed ∪ oldActive (actualPop G T x newborn) ∪ U'
    rw [hNew]
    exact hS'
  · change (afterPop T.queue newborn).current=[] → (afterPop T.queue newborn).next=[]
    unfold afterPop
    cases he : T.queue.current with
    | nil => rw [he] at hh; cases hh
    | cons y ys =>
      cases ys with
      | nil => simp
      | cons z zs => simp

#print axioms initial_invariant
#print axioms restart_invariant
#print axioms pop_invariant
end JSP960.CriticalQuery.FixedSample
