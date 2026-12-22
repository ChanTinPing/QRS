module

public import TrueFourCycleForwardRootCap
public import BookJointSurvivalPhysicalRawCap
@[expose] public section

/-! A long genuine forward ancestry would already violate the existing
raw-walk depth cap. The switched mark is its root and removed once;
every later mark uses the original common coordinate. This prevents
a fresh union bound over unbounded forward candidate sets. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped List
noncomputable section

variable {E I : Type*} [DecidableEq E]

def activeTaggedDeleteTrace (f : I → SharedDeleteMark E) :
    (Finset E × Finset E) → List I → List I
  | _, [] => []
  | G,q::L =>
    let T := f q
    let tail := activeTaggedDeleteTrace f (commonDeleteStep G T) L
    if acceptLeft G.1 T ≠ acceptRight G.2 T then q::tail else tail

theorem activeTaggedDeleteTrace_map (f : I → SharedDeleteMark E)
    (G : Finset E × Finset E) (L : List I) :
    (activeTaggedDeleteTrace f G L).map f = actualActiveDeleteTrace G (L.map f) := by
  induction L generalizing G with
  | nil => rfl
  | cons q L ih =>
    by_cases h : acceptLeft G.1 (f q) ≠ acceptRight G.2 (f q) <;>
      simp [activeTaggedDeleteTrace,actualActiveDeleteTrace,h,ih]

theorem activeTaggedDeleteTrace_sublist (f : I → SharedDeleteMark E)
    (G : Finset E × Finset E) (L : List I) :
    (activeTaggedDeleteTrace f G L).Sublist L := by
  induction L generalizing G with
  | nil => rfl
  | cons q L ih =>
    by_cases h : acceptLeft G.1 (f q) ≠ acceptRight G.2 (f q)
    · simpa only [activeTaggedDeleteTrace,ite_eq_left h] using (ih _).cons_cons q
    · simpa only [activeTaggedDeleteTrace,ite_eq_right h] using (ih _).cons q

def tagActiveOrdinal (f : I → SharedDeleteMark E) (G : Finset E × Finset E)
    (L : List I) (i : Fin (actualActiveDeleteTrace G (L.map f)).length) : I :=
  (activeTaggedDeleteTrace f G L).get ⟨i.val,by
    have h := congrArg List.length (activeTaggedDeleteTrace_map f G L)
    rw [List.length_map] at h
    exact h.symm ▸ i.isLt⟩

theorem tagActiveOrdinal_matches (f : I → SharedDeleteMark E) (G : Finset E × Finset E)
    (L : List I) (i : Fin (actualActiveDeleteTrace G (L.map f)).length) :
    f (tagActiveOrdinal f G L i) = (actualActiveDeleteTrace G (L.map f)).get i := by
  have hLen := congrArg List.length (activeTaggedDeleteTrace_map f G L)
  rw [List.length_map] at hLen
  have hi : i.val < (activeTaggedDeleteTrace f G L).length := hLen.symm ▸ i.isLt
  have h := congrArg (fun l : List (SharedDeleteMark E) => l[i.val]?) (activeTaggedDeleteTrace_map f G L)
  rw [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem i.isLt] at h
  exact Option.some.inj h

theorem tagActiveOrdinal_mem (f : I → SharedDeleteMark E) (G : Finset E × Finset E)
    (L : List I) (i : Fin (actualActiveDeleteTrace G (L.map f)).length) :
    tagActiveOrdinal f G L i∈L :=
  (activeTaggedDeleteTrace_sublist f G L).subset (List.get_mem _ _)

theorem tagActiveOrdinal_ascending (f : I → SharedDeleteMark E) (G : Finset E × Finset E)
    (L : List I) (r : I → I → Prop) (hL : L.Pairwise r)
    (i j : Fin (actualActiveDeleteTrace G (L.map f)).length) (hij : i.val < j.val) :
    r (tagActiveOrdinal f G L i) (tagActiveOrdinal f G L j) :=
  List.pairwise_iff_get.mp (hL.sublist (activeTaggedDeleteTrace_sublist f G L))
    _ _ hij

theorem actual_ancestry_last_mark (H : Finset E) (L : List (SharedDeleteMark E))
    (i : Fin (actualActiveDeleteTrace (H,H) L).length) :
    (actualActiveAncestry H L i).getLast?=some i := by
  cases h : actualActiveParent H L i with
  | none => rw [actualActiveAncestry,h,List.getLast?_singleton]
  | some j => rw [actualActiveAncestry,h,List.getLast?_append,List.getLast?_singleton]; rfl

theorem actual_ancestry_parent_chain (H : Finset E) (L : List (SharedDeleteMark E))
    (i : Fin (actualActiveDeleteTrace (H,H) L).length) :
    (actualActiveAncestry H L i).IsChain (fun a b => actualActiveParent H L b=some a) := by
  cases h : actualActiveParent H L i with
  | none => rw [actualActiveAncestry,h]; simp
  | some j =>
    rw [actualActiveAncestry,h,List.isChain_append]
    refine ⟨actual_ancestry_parent_chain H L j,by simp,?_⟩
    intro a ha b hb
    rw [actual_ancestry_last_mark] at ha
    simp at ha hb
    subst a
    subst b
    exact h
termination_by i.val
decreasing_by exact (actual_active_parent_certificate H L i j h).1

theorem actual_ancestry_only_head_root (H : Finset E) (L : List (SharedDeleteMark E))
    (i : Fin (actualActiveDeleteTrace (H,H) L).length) :
    ∃ r tail, actualActiveAncestry H L i=r::tail ∧ actualActiveParent H L r=none ∧
      ∀ j∈tail,actualActiveParent H L j≠none := by
  cases h : actualActiveParent H L i with
  | none =>
    refine ⟨i,[],?_,h,by simp⟩
    rw [actualActiveAncestry,h]
  | some j =>
    obtain ⟨r,tail,hA,hR,hT⟩ := actual_ancestry_only_head_root H L j
    refine ⟨r,tail++[i],?_,hR,?_⟩
    · rw [actualActiveAncestry,h]
      change actualActiveAncestry H L j++[i]=_
      rw [hA,List.cons_append]
    · intro k hk
      rcases List.mem_append.mp hk with hk|hk
      · exact hT k hk
      · obtain rfl := List.mem_singleton.mp hk
        rw [h]
        exact Option.some_ne_none _
termination_by i.val
decreasing_by exact (actual_active_parent_certificate H L i j h).1

theorem twoClockOrder_strict_raw {d : ℕ} (i : Fin d) (x : RawTwoTape d)
    (hx : Function.Injective x) :
    (twoClockOrder i x).Pairwise (fun a b => x a < x b) := by
  let L := twoClockOrder i x
  have hle : L.Pairwise (fun u v => x u ≤ x v) := by
    simpa only [L,twoClockOrder,decide_eq_true_eq] using
      (List.pairwise_mergeSort (le := fun u v => decide (x u ≤ x v))
        (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
        (fun a b => by simp [le_total]) (twoClockRoster i))
  have hn : L.Pairwise (· ≠ ·) :=
    (List.mergeSort_perm _ _).symm.nodup (twoClockRoster_nodup i)
  rw [List.pairwise_iff_get] at hle hn ⊢
  exact fun a b hab => lt_of_le_of_ne (hle a b hab) (fun h => hn a b hab (hx h))

set_option maxHeartbeats 1300000 in
theorem actual_forward_ancestry_under_original_raw_cap {d D : ℕ}
    (H : Finset Edge) (label : Fin d → Offer) (pivot : Fin d) (x : RawTwoTape d)
    (hx : Function.Injective x) (pool : Finset Offer) (hPool : ∀ j,label j∈pool)
    (prio : Offer → ℝ) (hClock : ∀ j,prio (label j)=x (j,false))
    (hCap : ¬rawOfferWalkWithin pool prio D)
    (a : Fin (actualActiveDeleteTrace (H,H) (trueResampleSchedule label pivot x)).length) :
    (actualActiveAncestry H (trueResampleSchedule label pivot x) a).length≤D := by
  let L := twoClockOrder pivot x
  let marks := trueResampleSchedule label pivot x
  let A := actualActiveDeleteTrace (H,H) marks
  let tag (j : Fin A.length) : Fin d × Bool :=
    tagActiveOrdinal (trueFlaggedMark label pivot) (H,H) L j
  have hM (j : Fin A.length) : trueFlaggedMark label pivot (tag j) = A.get j :=
    tagActiveOrdinal_matches (trueFlaggedMark label pivot) (H,H) L j
  obtain ⟨root,tail,hT,hR,hTail⟩ := actual_ancestry_only_head_root H marks a
  have hNonpivot (j : Fin A.length) (hj : j∈tail) : (tag j).2=false := by
    have hAsym : ¬((A.get j).onLeft≠(A.get j).onRight) :=
      fun hh => hTail j hj ((actual_active_parent_root_iff H marks j).mpr hh)
    have hTag := tagActiveOrdinal_mem (trueFlaggedMark label pivot) (H,H) L j
    have hRoster : tag j∈twoClockRoster pivot := (List.mergeSort_perm _ _).mem_iff.mp hTag
    have hNe : (tag j).1≠pivot := by
      intro he
      apply hAsym
      rw [←hM j]
      exact (twoClock_flags_disagree_exact pivot (tag j) hRoster).mpr he
    exact ((mem_twoClockRoster pivot _).mp hRoster).resolve_right
      (fun h => hNe (congrArg Prod.fst h))
  let ls := tail.map (fun j => label (tag j).1)
  have hAscending : ls.Pairwise (fun a b => prio a < prio b) := by
    have hP := (actualActiveAncestry_strict H marks a).1
    rw [hT] at hP
    rw [List.pairwise_map]
    apply (List.pairwise_cons.mp hP).2.imp_of_mem
    intro j k hj hk hlt
    have h := tagActiveOrdinal_ascending (trueFlaggedMark label pivot) (H,H) L
      (fun a b => x a < x b) (twoClockOrder_strict_raw pivot x hx) j k hlt
    rw [hClock,hClock]
    change x (tag j) < x (tag k) at h
    have hjx : ((tag j).1,false)=tag j := Prod.ext rfl (hNonpivot j hj).symm
    have hkx : ((tag k).1,false)=tag k := Prod.ext rfl (hNonpivot k hk).symm
    rwa [hjx,hkx]
  have hLink : ls.IsChain (fun U T => ∃ e∈faceEdges U,e∈faceEdges T) := by
    have hPath := actual_ancestry_parent_chain H marks a
    rw [hT] at hPath
    rw [List.isChain_map]
    apply hPath.tail.imp
    intro j k hJK
    obtain ⟨_,he⟩ := actual_active_parent_certificate H marks k j hJK
    rw [←hM j,←hM k] at he
    exact Finset.not_disjoint_iff.mp he
  have hDescending : ls.reverse.Pairwise (fun U T => prio T < prio U) :=
    List.pairwise_reverse.mpr hAscending
  have hReverseLink : ls.reverse.IsChain (fun U T => ∃ e∈faceEdges U,e∈faceEdges T) := by
    rw [List.isChain_reverse]
    exact hLink.imp (fun U T h => by obtain ⟨e,h₁,h₂⟩ := h; exact ⟨e,h₂,h₁⟩)
  change (actualActiveAncestry H marks a).length≤D
  rw [hT,List.length_cons]
  by_cases h : tail.length+1≤D
  · exact h
  exfalso
  have hLen : D≤ls.reverse.length := by
    simp [ls]
    omega
  apply hCap
  refine ⟨ls.reverse.take D,by rw [List.length_take,Nat.min_eq_left hLen],?_,hReverseLink.take _,hDescending.take⟩
  intro T hT
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp (List.mem_of_mem_take hT))
  exact hPool _


end
end JSP960.TrueFourCycle

