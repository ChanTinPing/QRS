module

public import CriticalQueryActualLateMissTransfer
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section

theorem literal_prefix_takes_compose {A : Type*} (n j i : ℕ) (hj : j≤n) (hi : i≤j)
    (w : Path A n) :
    takeTape j i hi (takeTape n j hj w)=takeTape n i (hi.trans hj) w := by
  induction n generalizing j i with
  | zero =>
    have hj0 : j=0 := by omega
    have hi0 : i=0 := by omega
    subst j
    subst i
    rfl
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        change (w.1,takeTape j i _ (takeTape n j _ w.2))=
          (w.1,takeTape n i _ w.2)
        rw [ih]

theorem first_late_empty_prefix_property {W : ℕ} (K n j : ℕ) (hj : j≤n)
    (w : Path (IntegerAction W) n) :
    firstLateEmpty K n w=some j ↔ firstLateEmpty K j (takeTape n j hj w)=some j := by
  classical
  let v := takeTape n j hj w
  have hHistory (i : ℕ) (hi : i≤j) :
      finalHistory i [] (chronologicalFixedCounts (finiteCountCalendar n w) i)=
        finalHistory i [] (chronologicalFixedCounts (finiteCountCalendar j v) i) := by
    rw [count_calendar_prefix n i (hi.trans hj) w,count_calendar_prefix j i hi v,
      literal_prefix_takes_compose n j i hj hi w]
  have hSame (i : ℕ) (hi : i≤j) :
      i∈lateEmptyCandidates K n w↔i∈lateEmptyCandidates K j v := by
    unfold lateEmptyCandidates
    simp only [mem_filter,mem_range]
    simp only [hHistory i hi,(show (i<n+1) from Nat.lt_succ_of_le (hi.trans hj)),(show (i<j+1) from Nat.lt_succ_of_le hi),true_and]
  have hMin {m : ℕ} {a : Path (IntegerAction W) m} :
      firstLateEmpty K m a=some j ↔ j∈lateEmptyCandidates K m a ∧ ∀ i∈lateEmptyCandidates K m a,j ≤ i := by
    constructor
    · exact (first_late_empty_exact K m a).2 j
    · intro h
      have hn : (lateEmptyCandidates K m a).Nonempty := ⟨j,h.1⟩
      have hj1 := h.2 _ (min'_mem _ hn)
      have hj2 := min'_le _ _ h.1
      have he := Nat.le_antisymm hj2 hj1
      simp only [firstLateEmpty,dite_eq_left hn,he]
  rw [hMin,hMin]
  constructor
  · intro h
    refine ⟨(hSame j le_rfl).mp h.1,?_⟩
    intro i hi
    have hi' : i≤j := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)
    exact h.2 i ((hSame i hi').mpr hi)
  · intro h
    refine ⟨(hSame j le_rfl).mpr h.1,?_⟩
    intro i hi
    by_cases hh : i≤j
    · exact h.2 i ((hSame i hh).mp hi)
    · exact (Nat.lt_of_not_ge hh).le

abbrev ExactLateStopTape (W T r : ℕ) := Option (Σ j : Fin (T+1),CriticalExactPrefixTape W j.val r)

def exactLateStopReadout (W K T r : ℕ) (a : CriticalExactPrefixTape W T r) :
    ExactLateStopTape W T r :=
  match firstLateEmpty K T a.1 with
  | none=>none
  | some j=>if hj : j<T+1 then some ⟨⟨j,hj⟩,
      (takeTape T j (Nat.le_of_lt_succ hj) a.1,takeTape T j (Nat.le_of_lt_succ hj) a.2)⟩ else none

theorem exact_late_stopping_tape_tv {W K T r : ℕ}
    (P Q : CriticalExactPrefixTape W T r→ℝ) (E : ℝ) (hE : EventTVBound P Q E) :
    letI : DecidableEq (ExactLateStopTape W T r) := Classical.decEq _
    EventTVBound (pushMass (exactLateStopReadout W K T r) P)
      (pushMass (exactLateStopReadout W K T r) Q) E := by
  classical
  exact eventTVBound_pushMass hE _

theorem generic_take_tape_law {A : Type*} [Fintype A] [DecidableEq A]
    (K : List A→FiniteLaw A) (h : List A) (n j : ℕ) (hj : j≤n) :
    mapLaw (pathLaw K h n) (takeTape n j hj)=pathLaw K h j := by
  apply finite_law_eq_of_path_means
  intro f
  rw [pathMean_mapLaw]
  change pathMean (pathLaw K h n) (fun z=>f (takeTape n j hj z))=pathMean (pathLaw K h j) f
  induction n generalizing j h with
  | zero =>
    have he : j=0 := by omega
    subst j
    have h0 : (fun z : Path A 0=>f (takeTape 0 0 hj z))=f := by funext z; cases z; rfl
    rw [h0]
  | succ n ih =>
    cases j with
    | zero =>
      change pathMean (pathLaw K h (n+1)) (fun _=>f PUnit.unit)=pathMean (nilLaw : FiniteLaw (Path A 0)) f
      rw [finite_path_mean_const]
      simp [pathMean,nilLaw]
      erw [Finset.sum_singleton]
    | succ j =>
      change pathMean (join (K h) (fun a=>pathLaw K (a::h) n))
        (fun w=>f (w.1,takeTape n j _ w.2))=pathMean (join (K h) (fun a=>pathLaw K (a::h) j)) f
      erw [pathMean_join_exact,pathMean_join_exact]
      unfold pathMean
      apply sum_congr rfl
      intro a _
      congr 1
      exact ih (a::h) j (Nat.le_of_succ_le_succ hj) (fun v=>f (a,v))

#print axioms first_late_empty_prefix_property
#print axioms exact_late_stopping_tape_tv
#print axioms generic_take_tape_law
end
end JSP960.CriticalQuery.FixedSample

