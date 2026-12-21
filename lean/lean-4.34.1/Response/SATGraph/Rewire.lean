module

public import Response.SATGraph.Repair
public import Response.SATGraph.Suffix
@[expose] public section

/-!
# The last marked edges really are a simultaneous repair

For fixed words and fixed requests, split a uniform ordered physical
matching into two uniform batches. The volume of the second batch is
independent of the first injection. Forget the order of the first batch
only. The second batch still lists actual edges of the physical graph.
-/

open scoped Classical
open Real Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph.Bipartite

open Pairing
variable {J I L R A : Type} [Fintype J] [Fintype I] [Fintype L] [Fintype R] [Fintype A]
  (l : L → A) (r : R → A) (u : J → A) (v : I → A)

def rear (J I : Type) : I ↪ J ⊕ I := ⟨Sum.inr,Sum.inr_injective⟩

omit [Fintype A] [Fintype I] [Fintype J] in
theorem request_join :
    request (Sum.elim u v) = Sum.elim (request u) (request v) := by
  funext i
  cases i <;> rfl

def usable (l : L → A) (r : R → A) (u : J → A) (h : ℕ) : Prop :=
  ∀ a, pile u a + h ≤ cap l r a

omit [Fintype A] in
theorem usable_full (h : usable l r u (Fintype.card I)) :
    Nonempty ((blank flip (col l r)).Order (request (Sum.elim u v))) := by
  apply (fits _ _ _).mpr
  intro a
  change pile _ a ≤ _
  rw [pile_join]
  exact (Nat.add_le_add_left (pile_bound v a) _).trans (h a)

omit [Fintype A] [Fintype I] in
theorem usable_first {k : ℕ} (h : usable l r u k) :
    Nonempty ((blank flip (col l r)).Order (request u)) :=
  (fits _ _ _).mpr (fun a => (Nat.le_add_right _ _).trans (h a))

theorem front_stock (d : (blank flip (col l r)).Order (request u)) :
    ((blank flip (col l r)).sew d flip_flip).stock = tally l r (pile u) := by
  let : Nonempty ((blank flip (col l r)).Order (request u)) := ⟨d⟩
  funext s
  rcases s with ⟨b,a⟩
  have hx := (blank flip (col l r)).sew_stock d flip_flip (b,a)
  have hh : (blank flip (col l r)).stock (b,a) = pile (col l r) (b,a) := by
    unfold pile
    exact blank_stock flip (col l r) (b,a)
  rw [request_count,hh] at hx
  have hp := paired_count l r a (pile u) ((fits l r u).mp ‹_› a) b
  exact Nat.add_right_cancel ((Nat.add_comm _ _).trans (hx.trans hp.symm))

theorem enough_second (h : usable l r u (Fintype.card I))
    (P : Pairing flip (col l r)) (he : P.stock = tally l r (pile u)) :
    Nonempty (P.Order (request v)) := by
  apply (has_attachment _ _).mpr
  rintro ⟨b,a⟩
  rw [request_count,he]
  have hh := paired_count l r a (pile u) ((Nat.le_add_right _ _).trans (h a)) b
  have hs : pile u a + Fintype.card I ≤ pile (col l r) (b,a) := by
    cases b
    · rw [pile_false]; exact (h a).trans (min_le_left _ _)
    · rw [pile_true]; exact (h a).trans (min_le_right _ _)
  change pile v a ≤ _
  exact (pile_bound v a).trans (by omega)

omit [Fintype J] [Fintype I] [Fintype L] [Fintype R] [Fintype A] in
theorem last_addresses (d : (blank flip (col l r)).Order (request u))
    (a : ((blank flip (col l r)).sew d flip_flip).Order (request v)) :
    (rear J I).trans ((blank flip (col l r)).ordered
       ((blank flip (col l r)).combine d flip_flip a)) =
    ((blank flip (col l r)).sew d flip_flip).ordered a := by
  ext i <;> rfl

def pending (v : I → A) (P : Pairing flip (col l r))
    (F : Set (pairSpace L R) → Ticket I (L ⊕ R) → ℝ) : ℝ :=
  if _h : Nonempty (P.Order (request v)) then
    avg (uniform (P.Order (request v))) (fun a =>
      F (visible l r (P.sew a flip_flip)) (P.ordered a))
  else 0

omit [Fintype A] [Fintype J] in
theorem pending_eq (P : Pairing flip (col l r))
    (F : Set (pairSpace L R) → Ticket I (L ⊕ R) → ℝ)
    [hn : Nonempty (P.Order (request v))] :
    pending l r v P F =
      avg (uniform (P.Order (request v))) (fun a =>
        F (visible l r (P.sew a flip_flip)) (P.ordered a)) := by
  unfold pending
  split
  · rfl
  · contradiction

theorem joint_repair (h : usable l r u (Fintype.card I))
    [non : Nonempty ((blank flip (col l r)).Order (Sum.elim (request u) (request v)))]
    (F : Set (pairSpace L R) → Ticket I (L ⊕ R) → ℝ) :
    avg (uniform ((blank flip (col l r)).Order (Sum.elim (request u) (request v))))
      (fun d => F (visible l r ((blank flip (col l r)).sew d flip_flip))
        ((rear J I).trans ((blank flip (col l r)).ordered d))) =
    avg (uniform (Pool flip (col l r) ((deck l r).deal (pile u) (compatible l r)).stock))
      (fun P => pending l r v P.val F) := by
  let P := blank flip (col l r)
  let : Nonempty (P.Order (request u)) := usable_first l r u h
  let : ∀ d : P.Order (request u), Nonempty ((P.sew d flip_flip).Order (request v)) :=
    fun d => enough_second l r u v h _ (front_stock l r u d)
  rw [uniform_batches _ flip_flip]
  have ht := order_uniform (w := col l r) (a:=request u) flip_flip
      ((deck l r).deal (pile u) (compatible l r)) (front_stock l r u)
      (fun T => pending l r v T F)
  refine Eq.trans ?_ ht
  apply congrArg (avg _)
  funext d
  rw [pending_eq]
  apply congrArg (avg _)
  funext a
  rw [sew_combine,last_addresses]

theorem repair_average (h : usable l r u (Fintype.card I))
    [non : Nonempty ((blank flip (col l r)).Order (request (Sum.elim u v)))]
    (F : Set (pairSpace L R) → Ticket I (L ⊕ R) → ℝ) :
    avg (uniform ((blank flip (col l r)).Order (request (Sum.elim u v))))
      (fun d => F (Set.range ((blank flip (col l r)).ordered d))
        ((rear J I).trans ((blank flip (col l r)).ordered d))) =
    avg (uniform (Pool flip (col l r) ((deck l r).deal (pile u) (compatible l r)).stock))
      (fun P => pending l r v P.val F) := by
  have ht (a : J ⊕ I → Bool × A) (ha : a = Sum.elim (request u) (request v))
      [Nonempty ((blank flip (col l r)).Order a)] :
      avg (uniform ((blank flip (col l r)).Order a))
        (fun d => F (visible l r ((blank flip (col l r)).sew d flip_flip))
          ((rear J I).trans ((blank flip (col l r)).ordered d))) =
      avg (uniform (Pool flip (col l r) ((deck l r).deal (pile u) (compatible l r)).stock))
        (fun P => pending l r v P.val F) := by
    subst a
    exact joint_repair l r u v h F
  simpa only [visible_sew] using ht _ (request_join u v)

end Response.SATGraph.Bipartite
