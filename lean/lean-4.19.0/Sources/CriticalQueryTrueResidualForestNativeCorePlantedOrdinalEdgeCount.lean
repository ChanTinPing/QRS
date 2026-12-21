module

public import CriticalQueryTrueResidualForestNativeCorePlantedOrdinalEager
@[expose] public section

/-! The count decoder draws exactly one forward parent edge per nonroot;
this will turn a physical unicyclic edge-count upper bound into literal
no-extra-edge equality. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section

def ForestPlantedOrdinalParentGood (s : ℕ) (D : ForestPlantedOrdinalFrame) : Prop :=
  s≤D.known ∧ D.parentPairs.card=D.known-s ∧
    ∀ e∈D.parentPairs,e.1<e.2 ∧ s≤e.2 ∧ e.2<D.known

theorem forest_planted_ordinal_parent_good_step
    (s : ℕ) (D : ForestPlantedOrdinalFrame) (c : Option ℕ)
    (h : ForestPlantedOrdinalParentGood s D) (ha : c.isSome → D.processed<D.known) :
    ForestPlantedOrdinalParentGood s (D.step c) := by
  cases c with
  | none => exact h
  | some c =>
    let f := fun j : ℕ=>(D.processed,D.known+j)
    let N := (range c).image f
    have hf : Function.Injective f := by
      intro a b hab
      have hh := congrArg Prod.snd hab
      change D.known+a=D.known+b at hh
      omega
    have hDis : Disjoint D.parentPairs N := by
      apply disjoint_left.mpr
      intro e he hn
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
      have h := (h.2.2 (f j) he).2.2
      dsimp [f] at h
      omega
    have hN : N.card=c := by
      dsimp [N]
      rw [card_image_of_injective _ hf,card_range]
    change s≤D.known+c ∧ (D.parentPairs∪N).card=D.known+c-s ∧
      ∀ e∈D.parentPairs∪N,e.1<e.2 ∧ s≤e.2 ∧ e.2<D.known+c
    refine ⟨h.1.trans (Nat.le_add_right _ _),?_,?_⟩
    · rw [card_union_of_disjoint hDis,hN,h.2.1]
      have he := h.1
      omega
    · intro e he
      rcases mem_union.mp he with he|he
      · obtain ⟨h1,h2,h3⟩ := h.2.2 e he
        exact ⟨h1,h2,h3.trans_le (Nat.le_add_right _ _)⟩
      · obtain ⟨j,hj,rfl⟩:=mem_image.mp he
        have hp := ha (by simp)
        have hm := mem_range.mp hj
        have hS := h.1
        dsimp [f]
        omega

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 1150000 in
theorem forest_planted_actual_ordinal_parent_good
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (S : Finset V)
    (K : List V) (d : V) (W : ℕ) (hStart : active T.state.queue=K) (hEmpty : T.state.processed=∅)
    (hI : liveInvariant G S T.state) (hQ : T.quota=(S∩T.state.unseen).card)
    (hCap : ∀ x,(neighbors G x).card≤W+2)
    {h : List (Arrival (V:=V))} (hh : ForestPlantedEagerHistory G T S h) :
    ForestPlantedOrdinalParentGood K.length (forestPlantedHistoryFrame K.length W h) := by
  induction hh with
  | nil => simp [forestPlantedHistoryFrame,forestPlantedOrdinalDecode,
      ForestPlantedOrdinalFrame.empty,ForestPlantedOrdinalParentGood]
  | @step h hh ih =>
    let F := canonicalHistory G T h
    let a := forestPlantedEagerAnswer G F S
    let D := forestPlantedHistoryFrame K.length W h
    let L := forestPlantedHistoryBirths K h
    rw [forest_planted_history_frame_snoc]
    apply forest_planted_ordinal_parent_good_step _ _ _ ih
    intro ha
    obtain ⟨hLen,_,hQueue,_,_,_,_⟩ :=
      forest_planted_ordinal_eager_history G T S K d W hStart hEmpty hI hQ hCap hh
    change D.known=L.length at hLen
    change L.drop D.processed=active F.state.queue at hQueue
    cases hAct : F.state.queue.current with
    | nil =>
      have he : a=none := by simp [a,forestPlantedEagerAnswer,hAct]
      have hnone : ((forestPlantedArrivalCount W a).map Fin.val).isSome=false := by
        simp [he,forestPlantedArrivalCount]
      exact (Bool.false_ne_true (hnone.symm.trans ha)).elim
    | cons x old =>
      have hd : L.drop D.processed=x::(old++F.state.queue.next) := by
        simpa only [active,hAct,List.cons_append] using hQueue
      exact (forest_planted_label_at_queue_head L d x D.processed _ hd).1.trans_eq hLen.symm

omit [Fintype V] in
theorem forest_planted_actual_parent_edges_are_adjacent
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (S : Finset V)
    {h : List (Arrival (V:=V))} (hh : ForestPlantedEagerHistory G T S h) :
    ∀ e∈forestPlantedHistoryParentPairs G T h,G.Adj e.1 e.2 := by
  induction hh with
  | nil => simp [forestPlantedHistoryParentPairs]
  | @step h hh ih =>
    let F := canonicalHistory G T h
    let a := forestPlantedEagerAnswer G F S
    intro e he
    cases hAct : F.state.queue.current with
    | nil =>
      have ha : a=none := by simp [a,forestPlantedEagerAnswer,hAct]
      exact ih e (by simpa [forestPlantedHistoryParentPairs,F,ha,hAct] using he)
    | cons x old =>
      let B := children G x F.state.unseen S
      have ha : a=some (.inl B) := by simp [a,forestPlantedEagerAnswer,hAct,B,children]
      have he' : e∈forestPlantedHistoryParentPairs G T h∪forestPlantedPhysicalParentRow x B := by
        change e∈forestPlantedHistoryParentPairs G T (a::h) at he
        simpa only [forestPlantedHistoryParentPairs,ha,show (canonicalHistory G T h).state.queue.current=x::old from hAct] using he
      rcases mem_union.mp he' with he|he
      · exact ih e he
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp he
        exact (mem_filter.mp (mem_inter.mp hy).2).2

#print axioms forest_planted_actual_ordinal_parent_good
#print axioms forest_planted_actual_parent_edges_are_adjacent
end
end JSP960.CriticalQuery.FixedSample
