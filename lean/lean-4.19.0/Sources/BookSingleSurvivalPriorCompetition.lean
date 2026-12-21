module

public import BookSingleSurvivalDefectPaths
@[expose] public section

/-!
# Selected path witnesses include the genuinely necessary competitor losses

This is a deterministic implication about the private occurrence tape.
Eager reading does not mean visiting every candidate. A reached
candidate certifies that every strictly earlier competitor lost its own
child test. Equal-clock ties do not need any assertion here.
-/
namespace JSP960.BookSingleSurvival.PriorCompetition

open TerminalInvariants RemovalProcess Catalog Eager Visits
open scoped List
universe u v
noncomputable section

variable {O : Type u} {V : Type v} [LinearOrder V]

private theorem selected_with_prefix
    (call : O → V → List (Event O) × Bool) (t : V) (ord : List (O × V))
    (e : Event O) (he : e ∈ (orderedVisits call t ord).1) :
    ∃ pre p post, ord = pre ++ p :: post ∧ p.2 < t ∧
      (∀ q ∈ pre, q.2 < t → (call q.1 q.2).2 = false) ∧
      (e = .enter p.1 ∨
        (e ∈ (call p.1 p.2).1 ∧
          (.enter p.1 :: (call p.1 p.2).1) <+ (orderedVisits call t ord).1)) := by
  induction ord with
  | nil => simp [orderedVisits] at he
  | cons p rest ih =>
    obtain ⟨a,b⟩ := p
    by_cases hLt : b < t
    · cases hB : (call a b).2
      · have he' : e ∈ (.enter a :: (call a b).1) ++ (orderedVisits call t rest).1 := by
          simpa only [orderedVisits,hLt,ite_true,hB,Bool.false_eq_true,ite_false] using he
        rcases List.mem_append.mp he' with he' | he'
        · refine ⟨[],(a,b),rest,rfl,hLt,by simp,?_⟩
          rcases List.mem_cons.mp he' with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h,by
              simpa only [orderedVisits,hLt,ite_true,hB,Bool.false_eq_true,ite_false] using
                List.sublist_append_left (.enter a :: (call a b).1) (orderedVisits call t rest).1⟩
        · obtain ⟨pre,q,post,hs,hq,hfail,hcase⟩ := ih he'
          refine ⟨(a,b)::pre,q,post,by simp [hs],hq,?_,?_⟩
          · intro p hp hpLt
            rcases List.mem_cons.mp hp with rfl | hp
            · exact hB
            · exact hfail p hp hpLt
          · rcases hcase with h | ⟨h,hh⟩
            · exact Or.inl h
            · exact Or.inr ⟨h,hh.trans (by
                simpa only [orderedVisits,hLt,ite_true,hB,Bool.false_eq_true,ite_false] using
                  List.sublist_append_right (.enter a :: (call a b).1) (orderedVisits call t rest).1)⟩
      · have he' : e ∈ .enter a :: (call a b).1 := by
          simpa only [orderedVisits,hLt,ite_true,hB] using he
        refine ⟨[],(a,b),rest,rfl,hLt,by simp,?_⟩
        rcases List.mem_cons.mp he' with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h,by simp [orderedVisits,hLt,hB]⟩
    · have he' : e ∈ (orderedVisits call t rest).1 := by
        simpa only [orderedVisits,hLt,ite_false] using he
      obtain ⟨pre,q,post,hs,hq,hfail,hcase⟩ := ih he'
      refine ⟨(a,b)::pre,q,post,by simp [hs],hq,?_,?_⟩
      · intro p hp hpLt
        rcases List.mem_cons.mp hp with rfl | hp
        · exact (hLt hpLt).elim
        · exact hfail p hp hpLt
      · simpa only [orderedVisits,hLt,ite_false] using hcase

/-- At a reached candidate, every strictly earlier candidate in the
full *sorted* list has genuinely been tried and returned false. -/
theorem selected_earlier_fail
    (call : O → V → List (Event O) × Bool) (t : V) (ord : List (O × V))
    (hsorted : ord.Pairwise (fun p q => p.2 ≤ q.2))
    (e : Event O) (he : e ∈ (orderedVisits call t ord).1) :
    ∃ p ∈ ord, p.2 < t ∧
      (∀ q ∈ ord, q.2 < p.2 → (call q.1 q.2).2 = false) ∧
      (e = .enter p.1 ∨
        (e ∈ (call p.1 p.2).1 ∧
          (.enter p.1 :: (call p.1 p.2).1) <+ (orderedVisits call t ord).1)) := by
  obtain ⟨pre,p,post,hbreak,hLt,hfail,hcase⟩ := selected_with_prefix call t ord e he
  refine ⟨p,by simp [hbreak],hLt,?_,hcase⟩
  intro q hq hqLt
  have hq' : q ∈ pre ∨ q = p ∨ q ∈ post := by simpa [hbreak,List.mem_append] using hq
  rcases hq' with hh | rfl | hh
  · exact hfail q hh (hqLt.trans hLt)
  · exact (lt_irrefl _ hqLt).elim
  · rw [hbreak] at hsorted
    exact (not_lt_of_ge ((List.pairwise_cons.mp (List.pairwise_append.mp hsorted).2.1).1 _ hh)
      hqLt).elim

variable {Root : Type u} {g : Graph} {os : List Offer} {L : Nat}

/-- A deterministic necessary condition for a full chain. At each actual
step, all candidates earlier than the selected cutoff return false when
called in their *own* subtrees at their *own* times. -/
def pathConditions (get : Address Root g os L → V) :
    Nat → Call Root g os L → V → List (OfferType os) → Prop
  | _, _, _, [] => True
  | 0, _, _, _::_ => False
  | j+1, c, t, T::path =>
    ((c,T) ∈ catalog c ∧ get (c,T) < t ∧
      (∀ q ∈ catalog c, get q < get (c,T) →
        (canonicalVisits (nextCall q) j (get q) get).2 = false)) ∧
    pathConditions get j (nextCall (c,T)) (get (c,T)) path

theorem actual_path_with_competitor_losses (c : Call Root g os L)
    (fuel : Nat) (t : V) (get : Address Root g os L → V) (o : Address Root g os L)
    (he : .enter o ∈ (canonicalVisits c fuel t get).1) :
    ∃ path, path ≠ [] ∧ path.length ≤ fuel ∧
      (ancestryAddresses c path).getLast? = some o ∧
      ancestryEntries c path <+ (canonicalVisits c fuel t get).1 ∧
      pathConditions get fuel c t path := by
  induction fuel generalizing c t with
  | zero => simp [canonicalVisits,scannerVisits] at he
  | succ j ih =>
    let ord := ((catalog c).map (fun p => (p, get p))).mergeSort fun x y => decide (x.2 ≤ y.2)
    let recCall := fun p v => canonicalVisits (nextCall p) j v get
    have hs : ord.Pairwise (fun p q => p.2 ≤ q.2) := by
      have hh := List.pairwise_mergeSort
        (le := fun (x y : Address Root g os L × V) => decide (x.2 ≤ y.2))
        (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
        (fun a b => by
          rcases le_total a.2 b.2 with h | h
          · simp [h]
          · simp [h])
        ((catalog c).map (fun p => (p,get p)))
      simpa only [decide_eq_true_eq] using hh
    have hp : .enter o ∈ (orderedVisits recCall t ord).1 := by
      change .enter o ∈ (catalog c).map Event.read ++ (orderedVisits recCall t ord).1 at he
      rcases List.mem_append.mp he with hh | hh
      · obtain ⟨a,_,heq⟩ := List.mem_map.mp hh
        cases heq
      · exact hh
    obtain ⟨p,hPM,hLt,hFail,hFrom⟩ := selected_earlier_fail recCall t ord hs (.enter o) hp
    have hperm : ord.Perm ((catalog c).map (fun p => (p,get p))) := List.mergeSort_perm _ _
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp hPM)
    obtain ⟨owner,T⟩ := a
    have hx : owner = c := (catalog_mem.mp ha).1
    subst owner
    have hLocal : ∀ q ∈ catalog c, get q < get (c,T) →
        (canonicalVisits (nextCall q) j (get q) get).2 = false := by
      intro q hq hTime
      exact hFail (q,get q) (hperm.mem_iff.mpr (List.mem_map.mpr ⟨q,hq,rfl⟩)) hTime
    rcases hFrom with heq | ⟨h,hBlock⟩
    · have heq' : o = (c,T) := Event.enter.inj heq
      exact ⟨[T],by simp,by simp,by simp [ancestryAddresses,heq'],
        by simpa only [ancestryEntries,heq'] using List.singleton_sublist.mpr he,
        ⟨⟨ha,hLt,hLocal⟩,by cases j <;> trivial⟩⟩
    · obtain ⟨path,_,hLen,hFinal,hSub,hC⟩ := ih (nextCall (c,T)) (get (c,T)) h
      refine ⟨T::path,by simp,by simp [hLen],?_ ,?_ ,⟨⟨ha,hLt,hLocal⟩,hC⟩⟩
      · change ((c,T) :: ancestryAddresses (nextCall (c,T)) path).getLast? = some o
        rw [List.getLast?_cons, hFinal]
        rfl
      · exact ((hSub.cons_cons _).trans hBlock).trans (List.sublist_append_right _ _)

end
end JSP960.BookSingleSurvival.PriorCompetition
