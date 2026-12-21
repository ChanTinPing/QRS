module


public import BookSingleSurvivalCoupling
@[expose] public section

/-!
# First-read comparison in the upper direction

The decoder proves more than lower-direction synchronization: a genuine
conflict-free transcript is also replayable on the private occurrence tape.
Freezing determined core-clock reads is achieved by a program transformation,
without conditioning on the event that a transcript conforms.
-/

namespace JSP960.BookJointSurvival.FirstRead

open JSP960.BookSingleSurvival
open scoped BigOperators

universe u v w z

variable {O : Type u} {K : Type v} {V : Type w} {A : Type z}
variable [DecidableEq O] [DecidableEq K]

omit [DecidableEq O] [DecidableEq K] in
/-- An adaptive program can be replayed with different values outside its
actual queried trace. -/
theorem run_congr_on_reads (P : Program O V A) (f g : O → V)
    (h : ∀ o ∈ (P.run f).1, g o = f o) :
    P.run g = P.run f := by
  induction P with
  | stop a => rfl
  | ask o cont ih =>
    have h1 := h o (by simp [Program.run])
    have h2 : ∀ p ∈ ((cont (f o)).run f).1, g p = f p := fun p hp =>
      h p (by simpa only [Program.run] using List.mem_cons_of_mem o hp)
    simp only [Program.run,h1,ih (f o) h2]

/-- Use decoded private reads at types that were not already present in
the start register. Reads already present still run on their physical
values until the earlier exchange is undone. -/
def replayFrom (kind : O → K) (P : Program O V A)
    (s : Seen O K) (y : Tape O K V) (o : O) : V :=
  if s (kind o) = none then decode kind P s y (.inl o) else y (.inr (kind o))

theorem decode_run_eq_of_noConflict_aux (kind : O → K) (P : Program O V A)
    (s : Seen O K) (y : Tape O K V)
    (hOld : CompatibleReads kind s (P.run (fun o => y (.inr (kind o)))).1)
    (hN : NoConflict kind (P.run (fun o => y (.inr (kind o)))).1) :
    P.run (replayFrom kind P s y) = P.run (fun o => y (.inr (kind o))) := by
  induction P generalizing s y with
  | stop a => rfl
  | ask o cont ih =>
    let k := kind o
    let v := y (.inr k)
    let p := cont v
    let g : O → V := fun o => y (.inr (kind o))
    have hTrace : ((Program.ask o cont).run g).1 = o :: (p.run g).1 := rfl
    rw [show (fun o => y (.inr (kind o))) = g by rfl,hTrace] at hOld hN
    have hTail : NoConflict kind (p.run g).1 := fun x hx z hz he =>
      hN x (List.mem_cons_of_mem _ hx) z (List.mem_cons_of_mem _ hz) he
    have hPrior : CompatibleReads kind s (p.run g).1 := fun x hx z hz =>
      hOld x (List.mem_cons_of_mem _ hx) z hz
    cases hCur : s k with
    | none =>
      let s' := remember s k o
      have hCompat : CompatibleReads kind s' (p.run g).1 := by
        intro x hx z hz
        by_cases he : kind x = k
        · have hx' : x = o := hN x (List.mem_cons_of_mem _ hx) o (by simp) he
          have hz' : o = z := by simpa [s',he] using hz
          exact hz'.symm.trans hx'.symm
        · exact hPrior x hx z (by simpa only [s',remember_else he] using hz)
      have hx := ih v s' y hCompat hTail
      have hD : decode kind (Program.ask o cont) s y = exchange o k (decode kind p s' y) := by
        simp [decode,k,v,p,s',hCur]
      have hHead : replayFrom kind (Program.ask o cont) s y o = v := by
        simp only [replayFrom,show kind o = k by rfl,hCur,ite_true,hD,exchange_left,v]
        exact decode_preserves_seen kind p s' y k (by simp [s'])
      have hmixed : (p.run (replayFrom kind p s' y)).1 = (p.run g).1 :=
        congrArg Prod.fst hx
      have hEqReads : ∀ x ∈ (p.run (replayFrom kind p s' y)).1,
          replayFrom kind (Program.ask o cont) s y x = replayFrom kind p s' y x := by
        intro x hX
        have hX' : x ∈ (p.run g).1 := hmixed ▸ hX
        by_cases he : kind x = k
        · have hxO : x = o := hN x (List.mem_cons_of_mem _ hX') o (by simp) he
          subst x
          rw [hHead]
          simp [replayFrom,s',k,v]
        · have hxne : x ≠ o := fun h => he (h ▸ rfl)
          simp only [replayFrom, hD, s', remember_else he]
          split
          · exact exchange_other_left hxne _ _
          · rfl
      have hR := (run_congr_on_reads p _ _ hEqReads).trans hx
      simp only [Program.run,hHead]
      rw [show cont v = p by rfl]
      exact congrArg (fun R : List O × A => (o :: R.1,R.2)) hR
    | some z =>
      have hz : z = o := hOld o (by simp) z hCur
      subst z
      have hHead : replayFrom kind (Program.ask o cont) s y o = v := by
        simp [replayFrom,k,v,hCur]
      have hD : decode kind (Program.ask o cont) s y = decode kind p s y := by
        simp [decode,k,v,p,hCur]
      have hEq : replayFrom kind (Program.ask o cont) s y = replayFrom kind p s y := by
        funext x
        simp only [replayFrom,hD]
      simp only [Program.run,hHead]
      rw [show cont v = p by rfl,hEq]
      exact congrArg (fun R : List O × A => (o :: R.1,R.2)) (ih v s y hPrior hTail)


theorem decode_run_eq_of_noConflict (kind : O → K) (P : Program O V A)
    (y : Tape O K V)
    (h : NoConflict kind (P.run (fun o => y (.inr (kind o)))).1) :
    P.run (fun o => decode kind P (fun _ => none) y (.inl o)) =
      P.run (fun o => y (.inr (kind o))) := by
  have hF : (fun o : O => decode kind P (fun _ => none) y (.inl o)) =
      replayFrom kind P (fun _ => none) y := by
    funext o
    simp [replayFrom]
  rw [hF]
  exact decode_run_eq_of_noConflict_aux kind P (fun _ => none) y (fun _ _ _ hn => by cases hn) h

omit [DecidableEq O] [DecidableEq K] in
/-- A fixed list of selected physical clocks is substituted as constants
into the computation, not read from a private tape. -/
def freeze (pins : O → Option V) : Program O V A → Program O V A
  | .stop a => .stop a
  | .ask o cont =>
    match pins o with
    | none => .ask o fun v => freeze pins (cont v)
    | some v => freeze pins (cont v)

omit [DecidableEq O] [DecidableEq K] in
theorem run_freeze (P : Program O V A) (pins : O → Option V) (get : O → V) :
    (freeze pins P).run get =
      (((P.run (fun o => (pins o).getD (get o))).1).filter (fun o => (pins o).isNone),
       (P.run (fun o => (pins o).getD (get o))).2) := by
  induction P with
  | stop a => rfl
  | ask o cont ih =>
    cases h : pins o with
    | none => simp [freeze,Program.run,h,ih]
    | some v => simp [freeze,Program.run,h,ih]

variable [Fintype O] [Fintype K] [Fintype V]

/-- Exactly equal stopped mass in both directions on conflict-free sampled
traces. The test can inspect the trace as well as the answer. -/
theorem conflict_free_exact_mass (kind : O → K) (P : Program O V A)
    (q : V → ℝ) (good : List O × A → Prop) :
    tapeEventMass q (fun x : Tape O K V =>
      good (P.run (fun o => x (.inr (kind o)))) ∧
        NoConflict kind (P.run (fun o => x (.inr (kind o)))).1) =
    tapeEventMass q (fun x : Tape O K V =>
      good (P.run (fun o => x (.inl o))) ∧
        NoConflict kind (P.run (fun o => x (.inl o))).1) := by
  classical
  rw [← encode_eventMass kind P (fun _ => none) q
    (fun x => good (P.run (fun o => x (.inr (kind o)))) ∧
        NoConflict kind (P.run (fun o => x (.inr (kind o)))).1)]
  unfold tapeEventMass
  apply Finset.sum_congr rfl
  intro x _
  dsimp only
  by_cases h : NoConflict kind (P.run (fun o => x (.inl o))).1
  · exact @ite_cond_congr ℝ _ _ (Classical.propDecidable _) (Classical.propDecidable _) _ _
      (congrArg (fun r : List O × A =>
      good r ∧ NoConflict kind r.1)
      (encode_run_eq_of_noConflict kind P x h))
  · have hr : ¬NoConflict kind
        (P.run (fun o => encode kind P (fun _ => none) x (.inr (kind o)))).1 := by
      intro hbad
      have hEq := decode_run_eq_of_noConflict kind P (encode kind P (fun _ => none) x) hbad
      rw [decode_encode] at hEq
      exact h (hEq.symm ▸ hbad)
    simp [hr,h]

/-- For the upper bound, impose no no-conflict event in the independent
world. In applications use the frozen program for the predetermined core
clocks. The event on the true tape is kept intact. -/
theorem shared_success_on_noConflict_le_private
    (kind : O → K) (P : Program O V A) (q : V → ℝ) (hq : ∀ v, 0 ≤ q v)
    (good : List O × A → Prop) :
    tapeEventMass q (fun x : Tape O K V =>
      good (P.run (fun o => x (.inr (kind o)))) ∧
        NoConflict kind (P.run (fun o => x (.inr (kind o)))).1) ≤
    tapeEventMass q (fun x : Tape O K V =>
      good (P.run (fun o => x (.inl o)))) := by
  rw [conflict_free_exact_mass]
  classical
  unfold tapeEventMass
  apply Finset.sum_le_sum
  intro x _
  by_cases hy : good (P.run (fun o => x (.inl o)))
  · simp only [hy, ite_true, true_and]
    split
    · exact le_rfl
    · exact Finset.prod_nonneg (fun a _ => hq (x a))
  · simp [hy]


end JSP960.BookJointSurvival.FirstRead

