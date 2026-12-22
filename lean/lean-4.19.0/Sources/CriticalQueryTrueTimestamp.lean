module

public import CriticalQueryTrueChronology
public import CriticalQueryPhysicalTripleHist
@[expose] public section

/-!
# True fixed-size FIFO provides the indexing for collision certificates
Exact retained-label timestamps and genuine pop uniqueness, without any
distributional assertion about host labels.
-/
namespace JSP960.CriticalQuery.FixedSample.TrueChronology
open Finset FIFO Predictable
noncomputable section
variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {P S : Finset V} {K : ℕ}
variable (C : TrueChronology G P S K)

theorem retained_subset (hS : S⊆P) (i : ℕ) (hi : i≤K) :
    knownRetained (C.state i)⊆S := by
  rw [C.known_union hS i hi]
  apply biUnion_subset.mpr
  intro t ht
  obtain ⟨_,_,_,_,hSub⟩ := (C.transitions t (by have := mem_range.mp ht; omega)).birth_layout G S
  exact hSub.trans inter_subset_left

theorem step_processed_mono {T F : LiveState V} {o : Observation V}
    (h : TrueBFSStep G S T o F) : T.processed⊆F.processed := by
  cases h with
  | pop => exact subset_insert _ _
  | restart => rfl

theorem step_live_to_processed {T F : LiveState V} {o : Observation V}
    (h : TrueBFSStep G S T o F) (w : V) (hQ : active T.queue≠[]) :
    (active T.queue).headD w∈F.processed := by
  cases h with
  | pop x old he born hn hb =>
    have ha : active T.queue=x::(old++T.queue.next) := by simp [active,he]
    simp [ha,actualPop]
  | restart x hEmpty hx hD => exact (hQ hEmpty).elim

theorem processed_mono {i j : ℕ} (hij : i≤j) (hj : j≤K) :
    (C.state i).processed⊆(C.state j).processed := by
  induction hij with
  | refl => rfl
  | step hi ih =>
    refine (ih (by omega)).trans ?_
    exact step_processed_mono (C.transitions _ (Nat.lt_of_succ_le hj))

def popIndices : Finset ℕ := (range K).filter (fun i => active (C.state i).queue≠[])

def parent (fallback : V) (i : ℕ) : V := (active (C.state i).queue).headD fallback

def liveTail (i : ℕ) : Finset V := (active (C.state i).queue).tail.toFinset

theorem parent_live (w : V) (i : ℕ) (hi : i∈C.popIndices) :
    C.parent w i∈active (C.state i).queue := by
  have hh := (mem_filter.mp hi).2
  unfold parent
  cases hq : active (C.state i).queue with
  | nil => exact (hh hq).elim
  | cons => simp

theorem parent_notin_tail (hS : S⊆P) (w : V) (i : ℕ) (hi : i∈C.popIndices) :
    C.parent w i∉C.liveTail i := by
  have h := C.invariant hS i (Nat.le_of_lt (mem_range.mp (mem_filter.mp hi).1))
  have hh := (mem_filter.mp hi).2
  unfold parent liveTail
  cases hq : active (C.state i).queue with
  | nil => exact (hh hq).elim
  | cons =>
    have hND := h.1
    rw [hq] at hND
    simpa only [List.headD_cons,List.tail_cons,List.mem_toFinset] using (List.nodup_cons.mp hND).1

theorem parent_processed_after (w : V) (i : ℕ) (hi : i∈C.popIndices) :
    C.parent w i∈(C.state (i+1)).processed := by
  have hh := (mem_filter.mp hi).2
  exact step_live_to_processed (C.transitions i (mem_range.mp (mem_filter.mp hi).1)) w hh

theorem parent_inj (hS : S⊆P) (w : V) : Set.InjOn (C.parent w) ↑C.popIndices := by
  intro i hi j hj he
  have hh (i j : ℕ) (hi : i∈C.popIndices) (hj : j∈C.popIndices) (hij : i<j) :
      C.parent w i≠C.parent w j := by
    have hjK := mem_range.mp (mem_filter.mp hj).1
    have hd := C.processed_mono (show i+1≤j by omega) (Nat.le_of_lt hjK)
      (C.parent_processed_after w i hi)
    have hL : C.parent w j∈oldActive (C.state j) := List.mem_toFinset.mpr (C.parent_live w j hj)
    intro h
    exact disjoint_left.mp (C.invariant hS j (Nat.le_of_lt hjK)).2.2.2.1 hL (h ▸ hd)
  by_contra! hn
  rcases lt_or_gt_of_ne hn with hij|hji
  · exact hh i j hi hj hij he
  · exact hh j i hj hi hji he.symm

def birthColor (hK : 0<K) (x : V) : Fin K :=
  if h : ∃ j : Fin K, x∈C.births j.val then Classical.choose h else ⟨0,hK⟩

theorem birthColor_spec (hS : S⊆P) (hK : 0<K) (j : Fin K) (x : V)
    (hx : x∈C.births j.val) : C.birthColor hK x=j := by
  have he : ∃ z : Fin K, x∈C.births z.val := ⟨j,hx⟩
  rw [birthColor,dite_eq_left he]
  have hs : x∈C.births (Classical.choose he).val := Classical.choose_spec he
  apply Fin.ext
  by_contra! hne
  rcases lt_or_gt_of_ne hne with hL|hR
  · exact disjoint_left.mp (C.births_disjoint hS _ _ hL j.isLt) hs hx
  · exact disjoint_left.mp (C.births_disjoint hS _ _ hR (Classical.choose he).isLt) hx hs

theorem birthColorClass (hS : S⊆P) (hK : 0<K) (j : Fin K) (w : V) :
    colorClass (C.birthColor hK) (hostHits G w (knownRetained (C.state K))) j =
      hostHits G w (C.births j.val) := by
  ext x
  simp only [colorClass,hostHits,mem_filter]
  constructor
  · rintro ⟨⟨hKnown,ha⟩,h⟩
    obtain ⟨t,ht,hx⟩ := C.birth_of_known hS K le_rfl x hKnown
    have ht' := C.birthColor_spec hS hK ⟨t,ht⟩ x hx
    exact ⟨(congrArg Fin.val (ht'.symm.trans h)) ▸ hx,ha⟩
  · rintro ⟨hx,ha⟩
    rw [C.known_union hS K le_rfl]
    exact ⟨⟨mem_biUnion.mpr ⟨j.val,mem_range.mpr j.isLt,hx⟩,ha⟩,
      C.birthColor_spec hS hK j x hx⟩

theorem known_mono (hS : S⊆P) {i j : ℕ} (hij : i≤j) (hj : j≤K) :
    knownRetained (C.state i)⊆knownRetained (C.state j) := by
  rw [C.known_union hS i (hij.trans hj),C.known_union hS j hj]
  intro x hx
  obtain ⟨t,ht,hm⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨t,mem_range.mpr ((mem_range.mp ht).trans_le hij),hm⟩

#print axioms parent_inj
#print axioms birthColorClass
end
end JSP960.CriticalQuery.FixedSample.TrueChronology
