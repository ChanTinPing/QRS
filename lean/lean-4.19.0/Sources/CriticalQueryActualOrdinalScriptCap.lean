module

public import CriticalQueryActualOrdinalChildCap
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section

theorem ordinal_script_birth_count_bound {W : ℕ} (cap n : ℕ)
    (h : List (IntegerAction W)) (a : Path (IntegerAction W) n)
    (hAct : ordinalCountScriptGood cap n h a)
    (hPrev : ∀ k,some k∈h→k.val≤cap) :
    ∀ k,some k∈finalHistory n h a→k.val≤cap := by
  induction n generalizing h with
  | zero => exact hPrev
  | succ n ih =>
    change ∀ k,some k∈finalHistory n (a.1::h) a.2→k.val≤cap
    apply ih (a.1::h) a.2 hAct.2
    intro k hk
    rcases List.mem_cons.mp hk with he|he
    · have H := hAct.1
      rw [←he] at H
      exact H.2
    · exact hPrev k he

theorem ordinal_known_at_most_count_cap {W : ℕ} (cap : ℕ)
    (h : List (IntegerAction W)) (hCap : ∀ k,some k∈h→k.val≤cap) :
    (ordinalFromCounts h).known≤h.length*(cap+1) := by
  induction h with
  | nil => simp [ordinalFromCounts]
  | cons x h ih =>
    have hl := ih (fun k hk=>hCap k (List.mem_cons_of_mem _ hk))
    cases x with
    | none =>
      change (ordinalFromCounts h).known+1≤(h.length+1)*(cap+1)
      rw [Nat.add_mul,one_mul]
      omega
    | some k =>
      change (ordinalFromCounts h).known+k.val≤(h.length+1)*(cap+1)
      rw [Nat.add_mul,one_mul]
      have hk := hCap k List.mem_cons_self
      omega

theorem actual_empty_count_script_structural_cap {W : ℕ} (cap n : ℕ)
    (a : Path (IntegerAction W) n) (hAct : ordinalCountScriptGood cap n [] a) :
    let Q := ordinalFromCounts (finalHistory n [] a)
    ordinalCapInvariant Q cap ∧ Q.known≤n*(cap+1) := by
  have hCap := ordinal_script_birth_count_bound cap n [] a hAct (fun _ h=>False.elim (List.not_mem_nil h))
  refine ⟨ordinal_cap_of_counts_list cap _ hCap,?_⟩
  have hK := ordinal_known_at_most_count_cap cap _ hCap
  have hLength : ∀ j (ls : List (IntegerAction W)) (r : Path (IntegerAction W) j),
      (finalHistory j ls r).length=ls.length+j := by
    intro j
    induction j with
    | zero => simp [finalHistory]
    | succ j ih =>
      intro ls r
      change (finalHistory j (r.1::ls) r.2).length=ls.length+(j+1)
      rw [ih,List.length_cons]
      omega
  rw [hLength,List.length_nil,zero_add] at hK
  exact hK

#print axioms actual_empty_count_script_structural_cap
end
end JSP960.CriticalQuery.FixedSample
