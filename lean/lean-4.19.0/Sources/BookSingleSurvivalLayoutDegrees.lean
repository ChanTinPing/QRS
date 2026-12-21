module

public import BookSingleSurvivalPreparedWitness
@[expose] public section

/-!
# At most two initial child steps and one non-root fork

The first two claims are about the actual selected call addresses,
not about equality of host triangles. They give a uniform C_D^3
budget even when the two paths share arbitrary physical labels.
-/
namespace JSP960.BookSingleSurvival.LayoutDegrees
open TerminalInvariants RemovalProcess Catalog
open SelectedChildren CompetitionCones PathLayout PreparedWitness PathProjection
open scoped List BigOperators
universe u
noncomputable section

variable {Root : Type u} {g : Graph} {os : List Offer} {L : Nat}
local instance : DecidableEq Offer := Classical.decEq _

abbrev Ind (X : Layout Root os L) := Slots X.lenStem X.lenLeft X.lenRight

theorem clock_encoded (X : Layout Root os L) (focus : Root → Finset (HostEdge g))
    (i : Ind X) : Encoded focus (X.clock focus i) := by
  have core (r : Root) (p : List (OfferType os)) (hp : p.length ≤ L+1) (j : Fin p.length) :
      Encoded focus (addressAt (rootCall (L:=L) r (focus r)) p j) := by
    rw [Encoded,addressAt_root]
    refine ⟨p.take j.1,?_,rfl⟩
    rw [List.length_take]
    have := j.2
    omega
  rcases Layout.clock_on_path X focus i with ⟨j,hj⟩ | ⟨j,hj⟩
  · exact hj.symm ▸ core X.r _ X.hLeft j
  · exact hj.symm ▸ core X.s _ X.hRight j

/-- Every selected slot retains the parent history exactly up to the
configured depth; its chronological word just appends the child label. -/
theorem sibling_word {p q : Address Root g os L} (h : p.1 = q.1) :
    word p = p.1.history.back.reverse ++ [p.2] ∧
    word q = p.1.history.back.reverse ++ [q.2] := by
  exact ⟨rfl,by unfold word; rw [h]⟩

theorem different_children_same_parent {p q : Address Root g os L} (h : p.1 = q.1)
    (hne : p ≠ q) : p.2 ≠ q.2 := fun hEq => hne (Prod.ext h hEq)

private theorem same_length_prefix_equal {T : Type*} {a b whole : List T}
    (ha : a <+: whole) (hb : b <+: whole) (hLength : a.length = b.length) : a = b := by
  rw [List.prefix_iff_eq_take.mp ha, List.prefix_iff_eq_take.mp hb, hLength]

private theorem parent_le_of_child_prefixes {T : Type*} {p full1 full2 : List T} {a b : T}
    (hA : p ++ [a] <+: full1) (hB : p ++ [b] <+: full2) :
    p <+: full1 ∧ p <+: full2 := ⟨(List.prefix_append ..).trans hA,(List.prefix_append ..).trans hB⟩

/-- The two retained paths have a fork only at their longest common
prefix, and only when the two full paths use the same root. -/
theorem fork_named_by_stem (X : Layout Root os L) (focus : Root → Finset (HostEdge g))
    {a b : Ind X} (hAB : a ≠ b)
    (hp : (X.clock focus a).1 = (X.clock focus b).1) :
    X.r = X.s ∧ (X.clock focus a).1.history.back.reverse = X.stem := by
  let p := (X.clock focus a).1.history.back.reverse
  have hne := different_children_same_parent hp (fun h => hAB (X.clock_injective focus h))
  obtain ⟨hW1,hW2⟩ := sibling_word hp
  obtain ⟨_,h1⟩ := X.clock_selected focus a
  obtain ⟨_,h2⟩ := X.clock_selected focus b
  rw [hW1] at h1
  rw [hW2] at h2
  have htag : (X.clock focus a).1.root = (X.clock focus b).1.root := congrArg Call.root hp
  have same (p a b : List (OfferType os)) (u v : OfferType os)
      (h1 : p++[u] <+: a) (h2 : p++[v] <+: b) (huv : u ≠ v)
      (hAB : X.r = X.s) (hRight : a = X.stem ++ X.left) (hLeft : b = X.stem ++ X.right) :
      p = X.stem := by
    have h0 := parent_le_of_child_prefixes h1 h2
    have hP := X.hMax hAB p (hRight ▸ h0.1) (hLeft ▸ h0.2)
    have hNotStrict : X.stem.length ≤ p.length := by
      by_contra! hLt
      have hl : p.length+1 ≤ X.stem.length := by omega
      have hH (a : List (OfferType os)) (x : OfferType os)
          (hs : a = X.stem ++ X.left ∨ a = X.stem ++ X.right)
          (hp : p ++ [x] <+: a) :
          p ++ [x] = X.stem.take (p.length+1) := by
        have hh := List.prefix_iff_eq_take.mp hp
        simp only [List.length_append,List.length_singleton] at hh
        rcases hs with rfl | rfl <;> rwa [List.take_append_of_le_length hl] at hh
      have he := (hH a u (Or.inl hRight) h1).trans (hH b v (Or.inr hLeft) h2).symm
      exact huv (List.cons.inj (List.append_cancel_left he)).1
    exact hP.eq_of_length (Nat.le_antisymm hP.length_le hNotStrict)
  rcases h1 with ⟨h1t,h1w⟩ | ⟨h1t,h1w⟩ <;> rcases h2 with ⟨h2t,h2w⟩ | ⟨h2t,h2w⟩
  · have he := same_length_prefix_equal h1w h2w (by simp)
    exact (hne (List.cons.inj (List.append_cancel_left he)).1).elim
  · have hRS := h1t.symm.trans (htag.trans h2t)
    exact ⟨hRS,same p _ _ _ _ h1w h2w hne hRS rfl rfl⟩
  · have hRS := h2t.symm.trans (htag.symm.trans h1t)
    exact ⟨hRS,same p _ _ _ _ h2w h1w hne.symm hRS rfl rfl⟩
  · have he := same_length_prefix_equal h1w h2w (by simp)
    exact (hne (List.cons.inj (List.append_cancel_left he)).1).elim

def branchSide (X : Layout Root os L) (focus : Root → Finset (HostEdge g)) (i : Ind X) : Bool := by
  classical
  exact decide ((X.clock focus i).1.root = X.r ∧ word (X.clock focus i) <+: X.stem++X.left)

theorem branchSide_inj_equal_length (X : Layout Root os L) (focus : Root → Finset (HostEdge g))
    (i j : Ind X)
    (hSide : branchSide X focus i = branchSide X focus j)
    (hLen : (word (X.clock focus i)).length = (word (X.clock focus j)).length) : i = j := by
  classical
  apply X.clock_injective focus
  have hi := (X.clock_selected focus i).2
  have hj := (X.clock_selected focus j).2
  let P (k : Ind X) := (X.clock focus k).1.root = X.r ∧ word (X.clock focus k) <+: X.stem++X.left
  have hEq : P i ↔ P j := by
    unfold branchSide at hSide
    change decide (P i) = decide (P j) at hSide
    by_cases hI : P i <;> by_cases hJ : P j <;> simp_all
  by_cases h : P i
  · exact encoded_word_injective focus (clock_encoded X focus i) (clock_encoded X focus j)
      (h.1.trans (hEq.mp h).1.symm)
      (same_length_prefix_equal h.2 (hEq.mp h).2 hLen)
  · have ha := hi.resolve_left h
    have hb := hj.resolve_left (fun hh => h (hEq.mpr hh))
    exact encoded_word_injective focus (clock_encoded X focus i) (clock_encoded X focus j)
      (ha.1.trans hb.1.symm) (same_length_prefix_equal ha.2 hb.2 hLen)

def childrenOf (X : Layout Root os L) (focus : Root → Finset (HostEdge g))
    (c : Call Root g os L) : Finset (Ind X) := by
  classical
  exact Finset.univ.filter (fun i => (X.clock focus i).1 = c)

theorem childrenOf_spec (X : Layout Root os L) (focus : Root → Finset (HostEdge g))
    (c : Call Root g os L) (i : Ind X) :
    i ∈ childrenOf X focus c ↔ (X.clock focus i).1 = c := by
  classical
  simp [childrenOf]

theorem childrenOf_card_le (X : Layout Root os L) (focus : Root → Finset (HostEdge g))
    (c : Call Root g os L) : (childrenOf X focus c).card ≤ 2 := by
  have h := Finset.card_le_card_of_injOn (branchSide X focus) (t:=Finset.univ)
    (fun _ _ => Finset.mem_univ _) (s:=childrenOf X focus c) ?_
  · simpa using h
  · intro i hi j hj hEq
    have hc := ((childrenOf_spec X focus c i).mp hi).trans ((childrenOf_spec X focus c j).mp hj).symm
    apply branchSide_inj_equal_length X focus i j hEq
    unfold word
    rw [hc]
    simp

def rootIndices (X : Layout Root os L) (focus : Root → Finset (HostEdge g)) : Finset (Ind X) := by
  classical
  exact Finset.univ.filter (fun i => (X.clock focus i).1.history.back = [])

theorem rootIndices_card_le (X : Layout Root os L) (focus : Root → Finset (HostEdge g)) :
    (rootIndices X focus).card ≤ 2 := by
  have h := Finset.card_le_card_of_injOn (branchSide X focus) (t:=Finset.univ)
    (fun _ _ => Finset.mem_univ _) (s:=rootIndices X focus) ?_
  · simpa using h
  · intro i hi j hj hEq
    apply branchSide_inj_equal_length X focus i j hEq
    have hi' : (X.clock focus i).1.history.back = [] := (Finset.mem_filter.mp hi).2
    have hj' : (X.clock focus j).1.history.back = [] := (Finset.mem_filter.mp hj).2
    simp [word,hi',hj']

theorem encoded_parent_history (focus : Root → Finset (HostEdge g)) (o : Address Root g os L)
    (h : Encoded focus o) :
    o.1 = follow (rootCall o.1.root (focus o.1.root)) o.1.history.back.reverse := by
  obtain ⟨p,hp,he⟩ := h
  have ht : o.1.history.back = p.reverse := by
    have hw := congrArg (fun c : Call Root g os L => c.history.back) he
    change o.1.history.back = (follow (rootCall o.1.root (focus o.1.root)) p).history.back at hw
    rw [follow_history _ _ (by simpa [rootCall,History.empty] using hp)] at hw
    simpa [rootCall,History.empty] using hw
  rw [ht,List.reverse_reverse]
  exact he

/-- A second child forces the parent call to be the unique canonical
call at the common stem. Histories and root tags, not a count union over
possible physical labels, identify this call. -/
theorem fork_call_eq (X : Layout Root os L) (focus : Root → Finset (HostEdge g))
    (c : Call Root g os L) (hCard : 1 < (childrenOf X focus c).card) :
    c = follow (rootCall X.r (focus X.r)) X.stem := by
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hCard
  have hc := (childrenOf_spec X focus c i).mp hi
  obtain ⟨hRoot,hStem⟩ := fork_named_by_stem X focus hij
    (hc.trans ((childrenOf_spec X focus c j).mp hj).symm)
  have htag : (X.clock focus i).1.root = X.r := by
    rcases (X.clock_selected focus i).2 with h | h
    · exact h.1
    · exact h.1.trans hRoot.symm
  rw [← hc,← hStem,← htag]
  exact encoded_parent_history focus _ (clock_encoded X focus i)

def sites (X : Layout Root os L) (focus : Root → Finset (HostEdge g)) :
    Finset (Call Root g os L) := by
  classical
  exact Finset.univ.image (fun i : Ind X => (X.clock focus i).1)

theorem sites_children_disjoint (X : Layout Root os L) (focus : Root → Finset (HostEdge g)) :
    (↑(sites X focus) : Set (Call Root g os L)).PairwiseDisjoint (childrenOf X focus) := by
  intro x _ y _ hne
  refine Finset.disjoint_left.mpr fun i hx hy => hne ?_
  exact ((childrenOf_spec X focus x i).mp hx).symm.trans ((childrenOf_spec X focus y i).mp hy)

theorem sites_children_univ (X : Layout Root os L) (focus : Root → Finset (HostEdge g)) :
    (sites X focus).biUnion (childrenOf X focus) = Finset.univ := by
  classical
  ext i
  have hIn : (X.clock focus i).1 ∈ sites X focus :=
    Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  simp only [Finset.mem_univ,iff_true]
  exact Finset.mem_biUnion.mpr ⟨_,hIn,(childrenOf_spec X focus _ i).mpr rfl⟩

def rootSite (c : Call Root g os L) : Bool := by
  classical
  exact decide (c.history.back = [])

theorem rootSite_spec (c : Call Root g os L) :
    rootSite c = true ↔ c.history.back = [] := by
  simp [rootSite]

/-- Sum of the scale charges: root-selected steps pay a total of at
most two, and every other charge can occur only at the unique fork. -/
theorem scale_cost_le_three (X : Layout Root os L) (focus : Root → Finset (HostEdge g)) :
    (∑ c ∈ sites X focus,
      OffPathEnvelope.penalty (rootSite c) (childrenOf X focus c).card) ≤ 3 := by
  classical
  let R := (sites X focus).filter (fun c => rootSite c = true)
  let N := (sites X focus).filter (fun c => rootSite c = false)
  have hRe : R.biUnion (childrenOf X focus) = rootIndices X focus := by
    ext i
    rw [Finset.mem_biUnion]
    have hiff : i ∈ rootIndices X focus ↔ (X.clock focus i).1.history.back = [] := by
      simp [rootIndices]
    rw [hiff]
    constructor
    · rintro ⟨c,hc,hi⟩
      rw [(childrenOf_spec X focus c i).mp hi]
      exact (rootSite_spec c).mp (Finset.mem_filter.mp hc).2
    · intro hi
      refine ⟨(X.clock focus i).1,Finset.mem_filter.mpr ⟨?_,(rootSite_spec _).mpr hi⟩,
        (childrenOf_spec X focus _ i).mpr rfl⟩
      apply Finset.mem_image.mpr
      exact ⟨i,Finset.mem_univ _,rfl⟩
  have hRDis : (↑R : Set (Call Root g os L)).PairwiseDisjoint (childrenOf X focus) := by
    intro c hc d hd hne
    exact sites_children_disjoint X focus (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hd).1 hne
  have hR : ∑ c ∈ R, OffPathEnvelope.penalty (rootSite c) (childrenOf X focus c).card ≤ 2 := by
    calc
      _ = ∑ c ∈ R, (childrenOf X focus c).card := by
        apply Finset.sum_congr rfl
        intro c hc
        simp [OffPathEnvelope.penalty,(Finset.mem_filter.mp hc).2]
      _ = (rootIndices X focus).card := by rw [← Finset.card_biUnion hRDis,hRe]
      _ ≤ 2 := rootIndices_card_le X focus
  let C : Call Root g os L := follow (rootCall X.r (focus X.r)) X.stem
  have hN : ∑ c ∈ N, OffPathEnvelope.penalty (rootSite c) (childrenOf X focus c).card ≤ 1 := by
    calc
      _ ≤ ∑ c ∈ N, if c = C then (1:ℕ) else 0 := by
        apply Finset.sum_le_sum
        intro c hc
        rw [(Finset.mem_filter.mp hc).2]
        unfold OffPathEnvelope.penalty
        simp only [Bool.false_eq_true,ite_false]
        by_cases hh : c = C
        · simp [hh]
          have := childrenOf_card_le X focus C
          omega
        · have hcard : ¬ 1 < (childrenOf X focus c).card :=
            fun h => hh (fork_call_eq X focus c h)
          simp [hh]
          omega
      _ ≤ ∑ c ∈ (N ∪ {C}), if c = C then (1:ℕ) else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => by positivity)
      _ = 1 := by simp
  have hPart : R ∪ N = sites X focus := by
    ext c
    simp only [R,N,Finset.mem_union,Finset.mem_filter]
    cases rootSite c <;> simp
  have hPN : Disjoint R N := by
    refine Finset.disjoint_left.mpr ?_
    intro c hr hn
    exact Bool.noConfusion ((Finset.mem_filter.mp hr).2.symm.trans (Finset.mem_filter.mp hn).2)
  rw [← hPart,Finset.sum_union hPN]
  exact Nat.add_le_add hR hN

end
end JSP960.BookSingleSurvival.LayoutDegrees
