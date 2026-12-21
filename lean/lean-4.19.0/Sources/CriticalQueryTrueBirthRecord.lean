module

public import CriticalQueryActiveBirthWindow
public import CriticalQueryFrozenNeighbors
@[expose] public section

/-!
# True retained FIFO is a disjoint-birth chronological record
The abstract FIFO age identity applies to the true exploration including
restarts (a retained root is a one-element newborn batch).
-/
namespace JSP960.CriticalQuery.FixedSample
open FIFO Finset
variable {V : Type*} [DecidableEq V]

def observationBirth : Observation V → Finset V
  | .batch _ born => born
  | .restart x => {x}

theorem TrueBFSStep.birth_layout (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {T F : LiveState V} {y : Observation V} (h : TrueBFSStep G S T y F) :
    ∃ born : List V, born.Nodup ∧ born.toFinset=observationBirth y ∧
      active F.queue=(active T.queue).tail++born ∧ observationBirth y⊆S∩T.unseen := by
  cases h with
  | pop x old hx born hn hb =>
    refine ⟨born,hn,rfl,?_ ,?_⟩
    · exact fifo_exact_pop _ _ (by simp [hx])
    · simpa only [observationBirth,hb,children,inter_assoc] using
        (inter_subset_inter Subset.rfl (show hostHits G x T.unseen⊆T.unseen from filter_subset _ _) :
          S∩hostHits G x T.unseen⊆S∩T.unseen)
  | restart x hx hu hd =>
    refine ⟨[x],by simp,by simp [observationBirth],?_,?_⟩
    · simp [actualRestart, hx, fifo_exact_restart]
    · exact singleton_subset_iff.mpr hu

theorem TrueBFSStep.retained_birth_interface (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {T F : LiveState V} {y : Observation V} (h : TrueBFSStep G S T y F)
    (ht : liveInvariant G S T) :
    knownRetained F=knownRetained T∪observationBirth y ∧
      Disjoint (knownRetained T) (observationBirth y) ∧ F.unseen⊆T.unseen := by
  obtain ⟨B,hBN,hB,hQueue,hSub⟩ := h.birth_layout G S
  have hd : Disjoint (knownRetained T) (observationBirth y) :=
    disjoint_of_subset_right (hSub.trans inter_subset_right)
      (disjoint_union_left.mpr ⟨ht.2.2.2.2.1,ht.2.2.1⟩)
  refine ⟨?_,hd,?_⟩
  · cases h with
    | pop x old hx born hn hb =>
      have hQ : active T.queue=x::(old++T.queue.next) := by simp [active,hx]
      change insert x T.processed∪(active (actualPop G T x born).queue).toFinset = _
      simp only [knownRetained,oldActive,hQueue,hQ,List.tail_cons,List.toFinset_append,
        hB,List.toFinset_cons,observationBirth]
      ext z
      simp only [mem_union,mem_insert]
      tauto
    | restart x hx hu hD =>
      change T.processed∪(active (actualRestart T x).queue).toFinset = _
      simp only [knownRetained,oldActive,hQueue,hx,List.tail_nil,List.nil_append,
        hB,List.toFinset_nil,observationBirth,union_empty]
  · cases h with
    | pop x old hx born hn hb => exact sdiff_subset
    | restart x hx hu hd => exact erase_subset _ _

def observedBirths (trace : List (Observation V)) : Finset V :=
  trace.foldr (fun y a=>observationBirth y∪a) ∅

theorem TrueBFSRun.retained_births (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {T F : LiveState V} {tr : List (Observation V)} (h : TrueBFSRun G S T tr F)
    (ht : liveInvariant G S T) :
    knownRetained F=knownRetained T∪observedBirths tr := by
  induction h with
  | nil => simp [observedBirths]
  | cons T U F y ys hs htail ih =>
    rw [ih (hs.invariant G S ht),(hs.retained_birth_interface G S ht).1]
    simp [observedBirths,union_assoc]

theorem TrueBFSRun.unique_births (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {T F : LiveState V} {tr : List (Observation V)} (h : TrueBFSRun G S T tr F)
    (ht : liveInvariant G S T) :
    Disjoint (knownRetained T) (observedBirths tr) ∧
       tr.Pairwise (fun a b=>Disjoint (observationBirth a) (observationBirth b)) := by
  induction h with
  | nil => simp [observedBirths]
  | cons T U F y ys hs htail ih =>
    obtain ⟨hDU,hPw⟩ := ih (hs.invariant G S ht)
    obtain ⟨he,hd,_⟩ := hs.retained_birth_interface G S ht
    rw [he,disjoint_union_left] at hDU
    change Disjoint (knownRetained T) (observationBirth y∪observedBirths ys) ∧ _
    refine ⟨disjoint_union_right.mpr ⟨hd,hDU.1⟩,List.pairwise_cons.mpr ⟨?_,hPw⟩⟩
    intro z hz
    apply disjoint_of_subset_right _ hDU.2
    have hb : ∀ {tr : List (Observation V)}, z∈tr → observationBirth z⊆observedBirths tr := by
      intro tr hmem
      induction tr with
      | nil => simp at hmem
      | cons w ws ih =>
        rcases List.mem_cons.mp hmem with rfl | hw
        · exact subset_union_left
        · exact (ih hw).trans subset_union_right
    exact hb hz

#print axioms TrueBFSStep.retained_birth_interface
#print axioms TrueBFSRun.unique_births
end JSP960.CriticalQuery.FixedSample
