module

public import CriticalQueryCanonicalReady
@[expose] public section

/-!
# The positive early canonical path law needs no assumed readiness
Before r time slots the run cannot be inactive: a first inactive slot
would follow a positive shorter trace realized by one original sample,
with fewer than r processed vertices.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def takeTape {Z : Type*} : (n m : ℕ)→m≤n→Path Z n→Path Z m
  | _,0,_,_ => PUnit.unit
  | 0,m+1,h,_ => (Nat.not_succ_le_zero m h).elim
  | n+1,m+1,h,tr => (tr.1,takeTape n m (Nat.le_of_succ_le_succ h) tr.2)

theorem positive_canonical_prefix (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V)
    (n m : ℕ) (hm : m≤n) (hs : List (Arrival (V:=V))) (tr : Path (Arrival (V:=V)) n)
    (h : 0<(canonicalPathLaw G T n hs).mass tr) :
    0<(canonicalPathLaw G T m hs).mass (takeTape n m hm tr) := by
  induction n generalizing m hs with
  | zero =>
    have h0 : m=0 := by omega
    subst m
    simp [takeTape,canonicalPathLaw,pathLaw,nilLaw]
  | succ n ih =>
    cases m with
    | zero => simp [takeTape,canonicalPathLaw,pathLaw,nilLaw]
    | succ m =>
      let p := arrivalLaw G (canonicalSchedule G T hs)
      let Q := canonicalPathLaw G T n (tr.1::hs)
      change 0 < p.mass tr.1*Q.mass tr.2 at h
      have h1 := pos_of_mul_pos_left h (Q.nonneg _)
      have h2 := pos_of_mul_pos_right h (p.nonneg _)
      have ht := ih m (Nat.le_of_succ_le_succ hm) (tr.1::hs) tr.2 h2
      change 0<p.mass tr.1*(canonicalPathLaw G T m (tr.1::hs)).mass _
      exact mul_pos h1 ht

omit [Fintype V] in
theorem first_inactive_prefix (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V)
    (n : ℕ) (hs : List (Arrival (V:=V))) (tr : Path (Arrival (V:=V)) n)
    (h : ¬readyOnTape G T n hs tr) :
    ∃ m, ∃ hm : m<n,readyOnTape G T m hs (takeTape n m hm.le tr) ∧
      canonicalSchedule G T (finalHistory m hs (takeTape n m hm.le tr))=.inactive := by
  induction n generalizing hs with
  | zero => exact (h trivial).elim
  | succ n ih =>
    by_cases h0 : canonicalSchedule G T hs=.inactive
    · exact ⟨0,Nat.zero_lt_succ _,trivial,h0⟩
    · have hn : ¬readyOnTape G T n (tr.1::hs) tr.2 := fun h1=>h ⟨h0,h1⟩
      obtain ⟨m,hm,hr,hI⟩ := ih (tr.1::hs) tr.2 hn
      exact ⟨m+1,Nat.succ_lt_succ hm,⟨h0,hr⟩,hI⟩

omit [Fintype V] in
theorem final_history_observation_alignment (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (n : ℕ) (hs : List (Arrival (V:=V))) (tr : Path (Arrival (V:=V)) n)
    (obs : List (Observation V)) (h : obs.map fifoArrival=pathPayloads n tr) :
    canonicalHistory G T (finalHistory n hs tr)=finalCanonical G (canonicalHistory G T hs) obs := by
  induction n generalizing hs obs with
  | zero =>
    cases obs with
    | nil => rfl
    | cons o ys => simp [pathPayloads] at h
  | succ n ih =>
    cases obs with
    | nil => simp [pathPayloads] at h
    | cons o ys =>
      obtain ⟨h0,h1⟩ := List.cons.inj h
      have he := ih (tr.1::hs) tr.2 ys h1
      simp only [canonicalHistory,finalCanonical,finalHistory] at he ⊢
      rwa [h0]

theorem early_canonical_path_is_ready (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (r : ℕ) (hr : r≤P.card) (n : ℕ) (hn : n≤r)
    (tr : Path (Arrival (V:=V)) n) (hPos : 0<(canonicalPathLaw G (initCanonical P r hr) n []).mass tr) :
    readyOnTape G (initCanonical P r hr) n [] tr := by
  let T := initCanonical P r hr
  by_contra h
  obtain ⟨m,hm,hReady,hInactive⟩ := first_inactive_prefix G T n [] tr h
  let u := takeTape n m hm.le tr
  have hPr := positive_canonical_prefix G T n m hm.le [] tr hPos
  obtain ⟨obs,hObs,hTrace,hFeas,hAt⟩ := canonical_positive_trace G T m [] u hReady hPr
  have hEnd := final_history_observation_alignment G T m [] u obs hObs
  have hLen : obs.length=m := by
    have hL : ∀ n (tr : Path (Arrival (V:=V)) n),(pathPayloads n tr).length=n := by
      intro n tr
      induction n with
      | zero => rfl
      | succ n ih => simp [pathPayloads,ih]
    have h' := congrArg List.length hObs
    simpa only [List.length_map,hL] using h'
  have hN := short_feasible_canonical_never_exhausts G P r hr obs hTrace hFeas
    (by rw [hLen]; exact hm.trans_le hn)
  unfold canonicalSchedule at hInactive
  rw [hEnd] at hInactive
  exact hN hInactive

theorem early_canonical_unconditional_initial_path_atom (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (r : ℕ) (hr : r≤P.card) (n : ℕ) (hn : n≤r) (tr : Path (Arrival (V:=V)) n)
    (hPos : 0<(canonicalPathLaw G (initCanonical P r hr) n []).mass tr) :
    ∃ obs : List (Observation V),obs.map fifoArrival=pathPayloads n tr ∧
      canonicalTrace G (initCanonical P r hr) obs ∧ feasible P r obs ∧
      (canonicalPathLaw G (initCanonical P r hr) n []).mass tr=
        sliceMean P r (eagerWeight (fun _=>1) obs) :=
  canonical_positive_initial_path_atom G P r hr n tr (early_canonical_path_is_ready G P r hr n hn tr hPos) hPos

#print axioms early_canonical_unconditional_initial_path_atom
end
end JSP960.CriticalQuery.FixedSample
