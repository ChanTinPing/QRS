module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic
@[expose] public section

/-!
# Deferred decisions for the book occurrence scan

An adaptive program queries logical addresses, each with a fixed physical
type. It chooses future queries only from returned values. An eager read
is an ordinary query made before branching on the corresponding values;
same-address rereads are allowed.

The encoder swaps a new logical draw into the unexposed physical location.
It stops making swaps at the first type shared by distinct logical addresses.
The inverse traverses the same prefix from the physical array and undoes the
swaps from the end. This gives an exact coupling for finite i.i.d. clocks.
-/

namespace JSP960.BookSingleSurvival

universe u v w z

/-- A finite adaptive read program. A batch of eager reads can be encoded as
consecutive queries whose continuations postpone branching until the batch
has been read. -/
inductive Program (O : Type u) (V : Type w) (A : Type z)
  | stop (answer : A)
  | ask (loc : O) (next : V → Program O V A)

variable {O : Type u} {K : Type v} {V : Type w} {A : Type z}
variable [DecidableEq O] [DecidableEq K]

abbrev Tape (O : Type u) (K : Type v) (V : Type w) :=
  O ⊕ K → V

/-- Two coordinates of a combined tape are exchanged, all others fixed. -/
def exchange (o : O) (k : K) (x : Tape O K V) : Tape O K V :=
  fun a => x (Equiv.swap (Sum.inl o) (Sum.inr k) a)

@[simp] theorem exchange_left (o : O) (k : K) (x : Tape O K V) :
    exchange o k x (.inl o) = x (.inr k) := by simp [exchange]

@[simp] theorem exchange_right (o : O) (k : K) (x : Tape O K V) :
    exchange o k x (.inr k) = x (.inl o) := by simp [exchange]

theorem exchange_other_left {o p : O} (h : p ≠ o) (k : K) (x : Tape O K V) :
    exchange o k x (.inl p) = x (.inl p) := by
  unfold exchange
  rw [Equiv.swap_apply_of_ne_of_ne (by simpa) (by simp)]

theorem exchange_other_right (o : O) {k l : K} (h : l ≠ k) (x : Tape O K V) :
    exchange o k x (.inr l) = x (.inr l) := by
  unfold exchange
  rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa)]

@[simp] theorem exchange_involutive (o : O) (k : K) (x : Tape O K V) :
    exchange o k (exchange o k x) = x := by
  funext a
  change x ((Equiv.swap (Sum.inl o) (Sum.inr k)).trans
    (Equiv.swap (Sum.inl o) (Sum.inr k)) a) = x a
  rw [Equiv.swap_swap]
  rfl

/-- The register stores the first logical address of each already assigned
physical type. -/
abbrev Seen (O : Type u) (K : Type v) := K → Option O

def remember (s : Seen O K) (k : K) (o : O) : Seen O K :=
  Function.update s k (some o)

omit [DecidableEq O] in
@[simp] theorem remember_here (s : Seen O K) (k : K) (o : O) :
    remember s k o k = some o := Function.update_self _ _ _

omit [DecidableEq O] in
theorem remember_else {k l : K} (h : l ≠ k) (s : Seen O K) (o : O) :
    remember s k o l = s l := Function.update_of_ne h _ _

/-- Use independent occurrence values until a different occurrence asks for
an already assigned type. An exact reread uses the value already installed. -/
def encode (kind : O → K) : Program O V A → Seen O K → Tape O K V → Tape O K V
  | .stop _, _, x => x
  | .ask o cont, s, x =>
    match s (kind o) with
    | none => encode kind (cont (x (.inl o))) (remember s (kind o) o) (exchange o (kind o) x)
    | some p =>
      if p = o then encode kind (cont (x (.inr (kind o)))) s x else x

/-- On the encoded tape, the same prefix choices are recorded in the
assigned physical values. Undo the exchange after recursing. -/
def decode (kind : O → K) : Program O V A → Seen O K → Tape O K V → Tape O K V
  | .stop _, _, y => y
  | .ask o cont, s, y =>
    match s (kind o) with
    | none => exchange o (kind o)
      (decode kind (cont (y (.inr (kind o)))) (remember s (kind o) o) y)
    | some p =>
      if p = o then decode kind (cont (y (.inr (kind o)))) s y else y

theorem encode_preserves_seen (kind : O → K) (P : Program O V A)
    (s : Seen O K) (x : Tape O K V) (k : K) (h : s k ≠ none) :
    encode kind P s x (.inr k) = x (.inr k) := by
  induction P generalizing s x with
  | stop a => rfl
  | ask o cont ih =>
    cases hcur : s (kind o) with
    | none =>
      have hk : k ≠ kind o := by intro e; exact h (e ▸ hcur)
      have hus : remember s (kind o) o k ≠ none := by rwa [remember_else hk]
      simpa only [encode, hcur, exchange_other_right o hk] using
        (ih (x (.inl o)) _ (exchange o (kind o) x) hus)
    | some p =>
      by_cases eq : p = o
      · simpa only [encode, hcur, eq, ite_true] using
          (ih (x (.inr (kind o))) s x h)
      · simp [encode, hcur, eq]

theorem decode_preserves_seen (kind : O → K) (P : Program O V A)
    (s : Seen O K) (y : Tape O K V) (k : K) (h : s k ≠ none) :
    decode kind P s y (.inr k) = y (.inr k) := by
  induction P generalizing s y with
  | stop a => rfl
  | ask o cont ih =>
    cases hcur : s (kind o) with
    | none =>
      have hk : k ≠ kind o := by intro e; exact h (e ▸ hcur)
      have hus : remember s (kind o) o k ≠ none := by rwa [remember_else hk]
      simpa only [decode, hcur, exchange_other_right o hk] using
        (ih (y (.inr (kind o))) _ y hus)
    | some p =>
      by_cases eq : p = o
      · simpa only [decode, hcur, eq, ite_true] using
          (ih (y (.inr (kind o))) s y h)
      · simp [decode, hcur, eq]

theorem decode_encode (kind : O → K) (P : Program O V A)
    (s : Seen O K) (x : Tape O K V) : decode kind P s (encode kind P s x) = x := by
  induction P generalizing s x with
  | stop a => rfl
  | ask o cont ih =>
    cases hcur : s (kind o) with
    | none =>
      let P' := cont (x (.inl o))
      let s' := remember s (kind o) o
      let z := exchange o (kind o) x
      have hr : encode kind P' s' z (.inr (kind o)) = x (.inl o) := by
        rw [encode_preserves_seen kind P' s' z (kind o) (by simp [s'])]
        exact exchange_right o (kind o) x
      simp only [encode, hcur, decode]
      change exchange o (kind o)
        (decode kind (cont (encode kind P' s' z (.inr (kind o)))) s' (encode kind P' s' z)) = x
      rw [hr, show cont (x (.inl o)) = P' from rfl, ih (x (.inl o)) s' z]
      exact exchange_involutive o (kind o) x
    | some p =>
      by_cases eq : p = o
      · have hr := encode_preserves_seen kind (cont (x (.inr (kind o)))) s x
          (kind o) (by simp [hcur])
        simp only [encode, hcur, eq, ite_true, decode]
        rw [hr]
        exact ih (x (.inr (kind o))) s x
      · simp [encode, decode, hcur, eq]

theorem encode_decode (kind : O → K) (P : Program O V A)
    (s : Seen O K) (y : Tape O K V) : encode kind P s (decode kind P s y) = y := by
  induction P generalizing s y with
  | stop a => rfl
  | ask o cont ih =>
    cases hcur : s (kind o) with
    | none =>
      let P' := cont (y (.inr (kind o)))
      let s' := remember s (kind o) o
      let z := decode kind P' s' y
      have hr : z (.inr (kind o)) = y (.inr (kind o)) :=
        decode_preserves_seen kind P' s' y (kind o) (by simp [s'])
      simp only [decode, hcur, encode, exchange_left, exchange_involutive]
      change encode kind (cont (z (.inr (kind o)))) s' z = y
      rw [hr]
      exact ih (y (.inr (kind o))) s' y
    | some p =>
      by_cases eq : p = o
      · have hr := decode_preserves_seen kind (cont (y (.inr (kind o)))) s y
          (kind o) (by simp [hcur])
        simp only [encode, hcur, eq, ite_true, decode]
        rw [hr]
        exact ih (y (.inr (kind o))) s y
      · simp [encode, decode, hcur, eq]

/-- The whole adaptive fill, including paths stopped at a bad repeat, is
an exact permutation of the combined tape. -/
def tapeEquiv (kind : O → K) (P : Program O V A) (s : Seen O K) :
    Tape O K V ≃ Tape O K V where
  toFun := encode kind P s
  invFun := decode kind P s
  left_inv := decode_encode kind P s
  right_inv := encode_decode kind P s

/-- Execute the entire adaptive program, recording the logical queries. -/
def Program.run (get : O → V) : Program O V A → List O × A
  | .stop a => ([], a)
  | .ask o cont =>
    let tail := run get (cont (get o))
    (o :: tail.1, tail.2)

/-- One physical type may be read many times at the same logical address,
but never at two different logical addresses. -/
def NoConflict (kind : O → K) (qs : List O) : Prop :=
  ∀ o ∈ qs, ∀ p ∈ qs, kind o = kind p → o = p

/-- No conflict against already registered visits. -/
def CompatibleReads (kind : O → K) (s : Seen O K) (qs : List O) : Prop :=
  ∀ o ∈ qs, ∀ p, s (kind o) = some p → p = o

/-- A value is still on the ideal lane before its physical type is seen;
at the registered address the value is now on the physical lane. -/
def Agrees (kind : O → K) (s : Seen O K) (orig : O → V) (x : Tape O K V) : Prop :=
  ∀ o, (s (kind o) = none → x (.inl o) = orig o) ∧
    (s (kind o) = some o → x (.inr (kind o)) = orig o)

theorem agrees_remember (kind : O → K) (s : Seen O K)
    (orig : O → V) (x : Tape O K V) (o : O)
    (ha : Agrees kind s orig x) (hn : s (kind o) = none) :
    Agrees kind (remember s (kind o) o) orig (exchange o (kind o) x) := by
  intro p
  by_cases h : kind p = kind o
  · constructor
    · intro hh
      rw [h, remember_here] at hh
      cases hh
    · intro hh
      rw [h, remember_here] at hh
      obtain rfl := Option.some.inj hh
      rw [exchange_right]
      exact (ha o).1 hn
  · have hp : p ≠ o := fun e => h (congrArg kind e)
    rw [remember_else h, exchange_other_left hp, exchange_other_right o h]
    exact ha p

/-- Before a repeat at different addresses, the synchronized true and
ideal executions have exactly the same trace and result. -/
theorem encode_run_eq_of_noConflict_aux (kind : O → K) (P : Program O V A)
    (s : Seen O K) (x : Tape O K V) (orig : O → V)
    (ha : Agrees kind s orig x)
    (hc : CompatibleReads kind s (P.run orig).1)
    (hn : NoConflict kind (P.run orig).1) :
    P.run (fun o => encode kind P s x (.inr (kind o))) = P.run orig := by
  induction P generalizing s x with
  | stop ans => rfl
  | ask o cont ih =>
    let tail := cont (orig o)
    have htailNo : NoConflict kind (tail.run orig).1 := by
      intro p hp r hr hpr
      exact hn p (List.mem_cons_of_mem _ hp) r (List.mem_cons_of_mem _ hr) hpr
    have htailOld : CompatibleReads kind s (tail.run orig).1 := by
      intro p hp r hr
      exact hc p (List.mem_cons_of_mem _ hp) r hr
    cases hcur : s (kind o) with
    | none =>
      have hv : x (.inl o) = orig o := (ha o).1 hcur
      let s' := remember s (kind o) o
      let x' := exchange o (kind o) x
      have henc : encode kind (Program.ask o cont) s x = encode kind tail s' x' := by
        simp [encode, hcur, hv, tail, s', x']
      have hclock : encode kind (Program.ask o cont) s x (.inr (kind o)) = orig o := by
        rw [henc, encode_preserves_seen kind tail s' x' _ (by simp [s'])]
        change exchange o (kind o) x (.inr (kind o)) = orig o
        rw [exchange_right, hv]
      have htailCom : CompatibleReads kind s' (tail.run orig).1 := by
        intro p hp r hr
        by_cases he : kind p = kind o
        · have hp' : p = o := hn p (List.mem_cons_of_mem _ hp) o (by simp [Program.run]) he
          have hr' : o = r := by
            simp only [s', he, remember_here, Option.some.injEq] at hr
            exact hr
          exact hr'.symm.trans hp'.symm
        · apply htailOld p hp r
          simpa only [s', remember_else he] using hr
      have hrun := ih (orig o) s' x' (agrees_remember kind s orig x o ha hcur) htailCom htailNo
      simp only [Program.run, hclock]
      rw [henc]
      change (o :: (tail.run (fun p => encode kind tail s' x' (.inr (kind p)))).1,
          (tail.run (fun p => encode kind tail s' x' (.inr (kind p)))).2) =
        (o :: (tail.run orig).1, (tail.run orig).2)
      rw [hrun]
    | some p =>
      have he : p = o := hc o (by simp [Program.run]) p hcur
      subst p
      have hv := (ha o).2 hcur
      have henc : encode kind (Program.ask o cont) s x = encode kind tail s x := by
        simp [encode, hcur, hv, tail]
      have hclock : encode kind (Program.ask o cont) s x (.inr (kind o)) = orig o := by
        rw [encode_preserves_seen kind (Program.ask o cont) s x _ (by simp [hcur])]
        exact hv
      have hrun := ih (orig o) s x ha htailOld htailNo
      simp only [Program.run, hclock]
      rw [henc]
      change (o :: (tail.run (fun p => encode kind tail s x (.inr (kind p)))).1,
          (tail.run (fun p => encode kind tail s x (.inr (kind p)))).2) =
        (o :: (tail.run orig).1, (tail.run orig).2)
      rw [hrun]

/-- The actual synchronization starts from an empty register. -/
theorem encode_run_eq_of_noConflict (kind : O → K) (P : Program O V A)
    (x : Tape O K V) (hn : NoConflict kind (P.run (fun o => x (.inl o))).1) :
    P.run (fun o => encode kind P (fun _ => none) x (.inr (kind o))) =
      P.run (fun o => x (.inl o)) := by
  refine encode_run_eq_of_noConflict_aux kind P (fun _ => none) x _ ?_ ?_ hn
  · intro o
    simp
  · intro o _ p he
    cases he

variable [Fintype O] [Fintype K]

/-- Independent identically weighted coordinates: the product mass on
the two tapes is invariant under the adaptive permutation. -/
def tapeWeight (q : V → ℝ) (x : Tape O K V) : ℝ :=
  ∏ a, q (x a)

theorem exchange_weight (q : V → ℝ) (x : Tape O K V) (o : O) (k : K) :
    tapeWeight q (exchange o k x) = tapeWeight q x :=
  Equiv.prod_comp (Equiv.swap (Sum.inl o) (Sum.inr k)) (fun a => q (x a))

theorem encode_weight (kind : O → K) (P : Program O V A)
    (s : Seen O K) (q : V → ℝ) (x : Tape O K V) :
    tapeWeight q (encode kind P s x) = tapeWeight q x := by
  induction P generalizing s x with
  | stop a => rfl
  | ask o cont ih =>
    cases hcur : s (kind o) with
    | none =>
      simp only [encode, hcur]
      exact (ih (x (.inl o)) _ _).trans (exchange_weight q x o (kind o))
    | some p =>
      by_cases h : p = o
      · simpa only [encode, hcur, h, ite_true] using ih (x (.inr (kind o))) s x
      · simp [encode, hcur, h]

/-- Marginals of the encoded tape are exactly the original marginals:
every bounded test has unchanged weighted expectation. -/
theorem encode_expectation [Fintype V] (kind : O → K) (P : Program O V A)
    (s : Seen O K) (q : V → ℝ) (f : Tape O K V → ℝ) :
    (∑ x : Tape O K V, tapeWeight q x * f (encode kind P s x)) =
      ∑ x : Tape O K V, tapeWeight q x * f x := by
  refine Fintype.sum_equiv (tapeEquiv kind P s) _ _ ?_
  intro x
  change tapeWeight q x * f (encode kind P s x) =
    tapeWeight q (encode kind P s x) * f (encode kind P s x)
  rw [encode_weight]

/-- Product mass of an event on the combined tape. -/
noncomputable def tapeEventMass [Fintype V] (q : V → ℝ)
    (E : Tape O K V → Prop) : ℝ := by
  classical
  exact ∑ x, if E x then tapeWeight q x else 0

theorem encode_eventMass [Fintype V] (kind : O → K) (P : Program O V A)
    (s : Seen O K) (q : V → ℝ) (E : Tape O K V → Prop) :
    tapeEventMass q (fun x => E (encode kind P s x)) = tapeEventMass q E := by
  classical
  simpa only [tapeEventMass, mul_ite, mul_one, mul_zero] using
    encode_expectation kind P s q (fun x => if E x then 1 else 0)

/-- Correct-marginal comparison, not just pathwise agreement: the genuine
(shared-type) execution succeeds at least on the product mass of
conflict-free successful ideal executions. Finite independent clocks can
have any common nonnegative mass table. -/
theorem shared_success_ge_independent_on_noConflict [Fintype V]
    (kind : O → K) (P : Program O V A) (q : V → ℝ) (hq : ∀ z, 0 ≤ q z)
    (good : A → Prop) :
    tapeEventMass q (fun x : Tape O K V => good (P.run (fun o => x (.inl o))).2 ∧
        NoConflict kind (P.run (fun o => x (.inl o))).1) ≤
    tapeEventMass q (fun x : Tape O K V => good (P.run (fun o => x (.inr (kind o)))).2) := by
  classical
  rw [← encode_eventMass kind P (fun _ => none) q
    (fun x => good (P.run (fun o => x (.inr (kind o)))).2)]
  unfold tapeEventMass
  apply Finset.sum_le_sum
  intro x _
  by_cases h : good (P.run (fun o => x (.inl o))).2 ∧
      NoConflict kind (P.run (fun o => x (.inl o))).1
  · have he := encode_run_eq_of_noConflict kind P x h.2
    simp only [h, ite_true, he]
    simp
  · simp only [h, ite_false]
    split
    · exact Finset.prod_nonneg (fun a _ => hq (x a))
    · exact le_rfl

end JSP960.BookSingleSurvival
