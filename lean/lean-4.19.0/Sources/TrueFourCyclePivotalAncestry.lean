module

public import BookSingleSurvivalPriorCompetition
public import TrueFourCycleTripleTelescope
@[expose] public section

/-! A nonzero genuine raw pivot has a positive, entered ancestry in
the failing sweep. Before the pivot, the same candidate is entered in
the surviving sweep, with its actual clock unchanged. Eager reads alone
are not interpreted as positive clock charges. -/
namespace JSP960.TrueFourCycle
open BookSingleSurvival.Visits
open scoped List
noncomputable section

section Ordered
variable {O V : Type*} [LinearOrder V]

theorem winning_entry (call : O → V → List (Event O) × Bool) (t : V)
    (L : List (O × V)) (bad : (orderedVisits call t L).2 = false) :
    ∃ a T b, L = a ++ T :: b ∧ T.2 < t ∧ (call T.1 T.2).2 = true ∧
      (∀ q ∈ a, q.2 < t → (call q.1 q.2).2 = false) ∧
      (.enter T.1 :: (call T.1 T.2).1) <+ (orderedVisits call t L).1 := by
  induction L with
  | nil => simp [orderedVisits] at bad
  | cons P L ih =>
    obtain ⟨p,v⟩ := P
    by_cases ht : v < t
    · cases h : (call p v).2
      · obtain ⟨a,T,b,hL,hT,hWin,hPre,hSub⟩ :=
          ih (by simpa only [orderedVisits,ite_eq_left ht,h,Bool.false_eq_true,ite_false] using bad)
        refine ⟨(p,v)::a,T,b,by simp [hL], hT,hWin,?_,?_⟩
        · intro q hq hq'
          rcases List.mem_cons.mp hq with rfl | hq
          · exact h
          · exact hPre q hq hq'
        · simpa only [orderedVisits,ite_eq_left ht,h,Bool.false_eq_true,ite_false] using
            hSub.trans (List.sublist_append_right (.enter p :: (call p v).1) _)
      · exact ⟨[],(p,v),L,rfl,ht,h,by simp,
          by simp [orderedVisits,ht,h]⟩
    · obtain ⟨a,T,b,hL,hT,hWin,hPre,hSub⟩ :=
        ih (by simpa only [orderedVisits,ite_eq_right ht] using bad)
      refine ⟨(p,v)::a,T,b,by simp [hL],hT,hWin,?_,?_⟩
      · intro q hq hq'
        rcases List.mem_cons.mp hq with rfl | hq
        · exact (ht hq').elim
        · exact hPre q hq hq'
      · simpa only [orderedVisits,ite_eq_right ht] using hSub

theorem winning_entry_earlier_fail (call : O → V → List (Event O) × Bool) (t : V)
    (L : List (O × V)) (hs : L.Pairwise (fun u v => u.2 ≤ v.2))
    (bad : (orderedVisits call t L).2 = false) :
    ∃ T ∈ L, T.2 < t ∧ (call T.1 T.2).2 = true ∧
      (∀ q ∈ L, q.2 < T.2 → (call q.1 q.2).2 = false) ∧
      (.enter T.1 :: (call T.1 T.2).1) <+ (orderedVisits call t L).1 := by
  obtain ⟨a,T,b,hL,hT,hWin,hPre,hSub⟩ := winning_entry call t L bad
  refine ⟨T,by simp [hL],hT,hWin,?_,hSub⟩
  intro q hq hq'
  rw [hL,List.mem_append,List.mem_cons] at hq
  rcases hq with hq | rfl | hq
  · exact hPre q hq (hq'.trans hT)
  · exact (lt_irrefl _ hq').elim
  · rw [hL] at hs
    exact (not_lt_of_ge ((List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).1 q hq) hq').elim

theorem winning_side_reads_and_rejects (call : O → V → List (Event O) × Bool)
    (t : V) (L : List (O × V)) (good : (orderedVisits call t L).2 = true)
    (T : O × V) (hm : T ∈ L) (ht : T.2 < t) :
    (call T.1 T.2).2 = false ∧
      (.enter T.1 :: (call T.1 T.2).1) <+ (orderedVisits call t L).1 := by
  induction L with
  | nil => cases hm
  | cons P L ih =>
    obtain ⟨p,v⟩ := P
    by_cases h : v < t
    · have hp : (call p v).2 = false := by
        cases he : (call p v).2
        · rfl
        · simp [orderedVisits,h,he] at good
      have hs : (orderedVisits call t L).2 = true :=
        by simpa only [orderedVisits,ite_eq_left h,hp,Bool.false_eq_true,ite_false] using good
      rcases List.mem_cons.mp hm with he | hm
      · subst T
        refine ⟨hp,?_⟩
        simpa only [orderedVisits,ite_eq_left h,hp,Bool.false_eq_true,ite_false] using
          List.sublist_append_left (.enter p :: (call p v).1) (orderedVisits call t L).1
      · obtain ⟨ht',hSub⟩ := ih hs hm
        refine ⟨ht',?_⟩
        simpa only [orderedVisits,ite_eq_left h,hp,Bool.false_eq_true,ite_false] using
          hSub.trans (List.sublist_append_right (.enter p :: (call p v).1) _)
    · have hs : (orderedVisits call t L).2 = true := by simpa [orderedVisits,h] using good
      rcases List.mem_cons.mp hm with he | hm
      · subst T
        exact (h ht).elim
      · obtain ⟨ht',hSub⟩ := ih hs hm
        exact ⟨ht',by simpa [orderedVisits,h] using hSub⟩

end Ordered

section Recursive
variable {O V T : Type*} [LinearOrder V]

private def menu (p : O → V) (L : List O) : List (O × V) :=
  (L.map fun o => (o,p o)).mergeSort (fun x y => decide (x.2 ≤ y.2))

private theorem mem_menu (p : O → V) (L : List O) (q : O × V) :
    q ∈ menu p L ↔ q.1 ∈ L ∧ q.2 = p q.1 := by
  rw [menu, (List.mergeSort_perm _ _).mem_iff]
  constructor
  · intro h
    obtain ⟨a,ha,he⟩ := List.mem_map.mp h
    subst q
    exact ⟨ha,rfl⟩
  · rintro ⟨ha,he⟩
    exact List.mem_map.mpr ⟨q.1,ha,Prod.ext rfl he.symm⟩

private theorem sorted_menu (p : O → V) (L : List O) :
    (menu p L).Pairwise (fun x y => x.2 ≤ y.2) := by
  unfold menu
  simpa only [decide_eq_true_eq] using List.pairwise_mergeSort
    (le := fun (x y : O × V) => decide (x.2 ≤ y.2))
    (fun a b c h₁ h₂ => decide_eq_true ((of_decide_eq_true h₁).trans (of_decide_eq_true h₂)))
    (fun a b => by simp [le_total]) _

/-- The witness explicitly orients the two roles: in the first clock
array this query survives, and in the second it fails. At each
nonpivotal type the child roles reverse, at the same physical time. -/
def PairedPivotPath (children : O → List O) (kind : O → T) (target : T) :
    ℕ → (O → V) → (O → V) → V → List O → List O → Prop
  | 0, _, _, _, _, _ => False
  | _+1, _, _, _, _, [] => False
  | k+1, left, right, t, roster, o :: path =>
    o ∈ roster ∧ right o < t ∧
    (scannerVisits children right k (right o) (children o)).2 = true ∧
    (.enter o :: (scannerVisits children right k (right o) (children o)).1) <+
      (scannerVisits children right (k+1) t roster).1 ∧
    (∀ v ∈ roster, right v < right o →
      (scannerVisits children right k (right v) (children v)).2 = false) ∧
    (∀ v ∈ roster, left v < t →
      (scannerVisits children left k (left v) (children v)).2 = false) ∧
    ((kind o = target ∧ path = []) ∨
      (kind o ≠ target ∧ left o = right o ∧
        (.enter o :: (scannerVisits children left k (left o) (children o)).1) <+
          (scannerVisits children left (k+1) t roster).1 ∧
        PairedPivotPath children kind target k right left (right o) (children o) path))

/-- If two capped eager scans differ on their answer and their tapes
differ only at one physical type, this produces a genuinely entered,
decreasing, alternating ancestry all the way to a read of that type.
An ordinary step stores both actual ledgers and all earlier failures.
No time cost is assigned here to an eager but nonentered read. -/
theorem paired_pivot_path_of_signed_difference (children : O → List O)
    (kind : O → T) (target : T) (k : ℕ) (left right : O → V)
    (hClock : ∀ o, kind o ≠ target → left o = right o)
    (t : V) (roster : List O)
    (hL : (scannerVisits children left k t roster).2 = true)
    (hR : (scannerVisits children right k t roster).2 = false) :
    ∃ P, PairedPivotPath children kind target k left right t roster P := by
  induction k generalizing left right t roster with
  | zero => simp [scannerVisits] at hR
  | succ k ih =>
    let D (p : O → V) (o : O) (v : V) := scannerVisits children p k v (children o)
    have hR' : (orderedVisits (D right) t (menu right roster)).2 = false := hR
    have hL' : (orderedVisits (D left) t (menu left roster)).2 = true := hL
    obtain ⟨q,hq,hqt,hqWin,hqPre,hqSub⟩ :=
      winning_entry_earlier_fail (D right) t (menu right roster) (sorted_menu _ _) hR'
    obtain ⟨hqM,hqTime⟩ := (mem_menu right roster q).mp hq
    let o := q.1
    have hoM : o ∈ roster := hqM
    have hoLt : right o < t := hqTime ▸ hqt
    have hoWin : (D right o (right o)).2 = true := hqTime ▸ hqWin
    have hoTrace : (.enter o :: (D right o (right o)).1) <+
        (scannerVisits children right (k+1) t roster).1 := by
      have hqSub' := hqTime ▸ hqSub
      exact hqSub'.trans (List.sublist_append_right _ _)
    have hoPre (v : O) (hv : v ∈ roster) (hvt : right v < right o) :
        (D right v (right v)).2 = false :=
      hqPre (v,right v) ((mem_menu right roster _).mpr ⟨hv,rfl⟩) (hqTime.symm ▸ hvt)
    have hlAll (v : O) (hv : v ∈ roster) (hvt : left v < t) :
        (D left v (left v)).2 = false :=
      (winning_side_reads_and_rejects (D left) t (menu left roster) hL'
        (v,left v) ((mem_menu left roster _).mpr ⟨hv,rfl⟩) hvt).1
    classical
    by_cases he : kind o = target
    · exact ⟨[o], hoM,hoLt,hoWin,hoTrace,hoPre,hlAll,Or.inl ⟨he,rfl⟩⟩
    · have hSame := hClock o he
      have hh := winning_side_reads_and_rejects (D left) t (menu left roster) hL'
        (o,left o) ((mem_menu left roster _).mpr ⟨hoM,rfl⟩) (hSame.symm ▸ hoLt)
      have hoTrace' : (.enter o :: (D left o (left o)).1) <+
          (scannerVisits children left (k+1) t roster).1 :=
        hh.2.trans (List.sublist_append_right _ _)
      have hf : (D left o (right o)).2 = false := hSame ▸ hh.1
      obtain ⟨P,hp⟩ := ih right left (fun u h => (hClock u h).symm)
        (right o) (children o) hoWin hf
      exact ⟨o::P,hoM,hoLt,hoWin,hoTrace,hoPre,hlAll,Or.inr ⟨he,hSame,hoTrace',hp⟩⟩

end Recursive
end
end JSP960.TrueFourCycle
