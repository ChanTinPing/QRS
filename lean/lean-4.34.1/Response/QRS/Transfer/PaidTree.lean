module

public import Response.QRS.Transfer.PaidPath
@[expose] public section

/-!
# Re-compression on finite independent trees

Every subtree carries a finite joint law of an answer and a record;
the record space may change at any compression. Each pair of children is
independent just before its gate. A node selects with the total mass of
its raw output, using a single normalizer across all pairs of records.
The root pays at most the sum of the local budgets.

This is conditional on a local compression certificate. No size bound
on the compressed records and no infinite-tree limit are asserted.
-/

open scoped NNReal Classical
open Finset
noncomputable section
namespace Response.QRS.PaidPath

variable {A : Type}

/-- A finite message, including its particular observation alphabet. -/
structure Msg (A : Type) where
  record : Type
  [finite : Fintype record]
  joint : record → Mass A

attribute [instance] Msg.finite

abbrev Gate (A : Type) := A → A → Mass A

def Msg.prior (p : Msg A) : Mass A := ∑ i, p.joint i

def Msg.raw [Fintype A] (K : Gate A) (p q : Msg A) : Msg A where
  record := p.record × q.record
  joint a := combine K (p.joint a.1) (q.joint a.2)

def Msg.join [Fintype A] (K : Gate A) (p q : Msg A) : Msg A where
  record := p.record × q.record
  joint := selected (Msg.raw K p q).joint

variable [Fintype A]

/-- In particular the normalizing fee of a gate is computed purely
from child priors, before any report is sampled. -/
theorem Msg.prior_raw (K : Gate A) (p q : Msg A) :
    (Msg.raw K p q).prior = combine K p.prior q.prior := by
  change ∑ t : p.record × q.record, combine K (p.joint t.1) (q.joint t.2) = _
  rw [Fintype.sum_prod_type]
  have hs (x : Mass A) : ∑ j, combine K x (q.joint j) = combine K x q.prior := by
    funext c
    simp only [combine, prior, Finset.sum_apply, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  simp only [hs]
  funext c
  simp only [combine, prior, Finset.sum_apply, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

inductive Tree (A : Type) where
  | leaf (p : Msg A)
  | fork (K : Gate A) (left right : Tree A)

namespace Tree

def size : Tree A → ℕ
  | leaf _ => 1
  | fork _ l t => l.size + t.size + 1

def eval : Tree A → Msg A
  | leaf p => p
  | fork K l t => Msg.join K l.eval t.eval

/-- The local rule can depend on the full finite message it actually
receives, and need not preserve its original record labels. -/
def approx (compress : Msg A → Msg A) : Tree A → Msg A
  | leaf p => compress p
  | fork K l t => compress (Msg.join K (l.approx compress) (t.approx compress))

/-- Charge positivity is required only for the exact tree. -/
def Valid : Tree A → Prop
  | leaf p => massTotal p.prior = 1
  | fork K l t => l.Valid ∧ t.Valid ∧
      0 < massTotal (combine K l.eval.prior t.eval.prior)

theorem eval_total (t : Tree A) (h : t.Valid) : massTotal t.eval.prior = 1 := by
  cases t with
  | leaf _ => exact h
  | fork K l u =>
    apply selected_total (Msg.raw K l.eval u.eval).joint
    change 0 < massTotal (Msg.raw K l.eval u.eval).prior
    rw [Msg.prior_raw]
    exact h.2.2

variable {r : ℕ} {η : ℝ} {compress : Msg A → Msg A}

/-- Only normalized inputs need to be covered. -/
def Certified (r : ℕ) (η : ℝ) (compress : Msg A → Msg A) : Prop :=
  ∀ p : Msg A, massTotal p.prior = 1 → Close r η p.joint (compress p).joint

theorem global_bound (h : Certified r η compress) (t : Tree A) (ht : t.Valid) :
    Close r (t.size * η) t.eval.joint (t.approx compress).joint := by
  induction t with
  | leaf p =>
    rw [size, Nat.cast_one, one_mul]
    exact h p ht
  | fork K l u ihl ihu =>
    have h₁ : Close r (l.size * η + u.size * η)
        (Msg.join K l.eval u.eval).joint
        (Msg.join K (l.approx compress) (u.approx compress)).joint :=
      (ihl ht.1).fuse (ihu ht.2.1) K
    have h₂ : massTotal (Msg.join K (l.approx compress) (u.approx compress)).prior = 1 := by
      unfold Msg.prior
      rw [← h₁.prior]
      exact (fork K l u).eval_total ht
    rw [size, Nat.cast_add, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_mul]
    exact h₁.trans (h _ h₂)

theorem root_error (h : Certified r η compress) (t : Tree A) (ht : t.Valid) :
    (t.approx compress).prior = t.eval.prior ∧
    (∑ u, |(∑ a, (paid r (t.eval.joint a) u : ℝ)) -
      ∑ b, (paid r ((t.approx compress).joint b) u : ℝ)|) / 2 ≤ t.size * η := by
  have he := global_bound h t ht
  exact ⟨he.prior.symm, he.terminal (t.eval_total ht)⟩

end Tree

/-- Physical output on one pair of records. Their input probabilities
multiply. Keep the raw gate output on the two posteriors; divide by
the common prior fee, not by a separate fee at each pair. -/
theorem Msg.join_joint (K : Gate A) (p q : Msg A) (i : p.record) (j : q.record) :
    (Msg.join K p q).joint (i,j) =
      (massTotal (p.joint i) * massTotal (q.joint j) /
        massTotal (combine K p.prior q.prior)) •
      combine K (normalizeMass (p.joint i)) (normalizeMass (q.joint j)) := by
  have split (x y : Mass A) :
      combine K x y =
        (massTotal x * massTotal y) • combine K (normalizeMass x) (normalizeMass y) := by
    funext c
    simp only [combine, Pi.smul_apply, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    calc
      x a * y b * K a b c = (massTotal x * normalizeMass x a) *
          (massTotal y * normalizeMass y b) * K a b c := by
        rw [normalized_weighted, normalized_weighted]
      _ = _ := by ring
  change (massTotal (Msg.raw K p q).prior)⁻¹ •
    combine K (p.joint i) (q.joint j) = _
  rw [Msg.prior_raw, split (p.joint i), smul_smul, div_eq_mul_inv, mul_comm]

namespace Boolean

/-- The three tables in the binary decomposition of the selected SAT update.
A product over the empty list is a deterministic true input. -/
def pair : Gate Bool := fun i j => unit (!(i && j))
def product : Gate Bool := fun i j => unit (i && j)
def accept : Gate Bool := fun i j =>
  if i then unit false else if j then unit true else 0

private theorem total (x : Mass Bool) :
    massTotal x = x true + x false := Fintype.sum_bool _

theorem product_bit {x y : Mass Bool} (hx : massTotal x = 1) (hy : massTotal y = 1) :
    massTotal (combine product x y) = 1 ∧
    combine product x y true = x true * y true := by
  rw [total] at hx hy
  constructor
  · rw [total]
    simp [combine, product, unit]
    calc
      _ = (x true + x false) * (y true + y false) := by ring
      _ = 1 := by rw [hx, hy, one_mul]
  · simp [combine, product, unit]

theorem pair_bit {x y : Mass Bool} (hx : massTotal x = 1) (hy : massTotal y = 1) :
    massTotal (combine pair x y) = 1 ∧
    combine pair x y true = 1 - x true * y true := by
  have e : massTotal (combine pair x y) = 1 := by
    rw [total] at hx hy ⊢
    simp [combine, pair, unit]
    calc
      _ = (x true + x false) * (y true + y false) := by ring
      _ = 1 := by rw [hx, hy, one_mul]
  refine ⟨e, eq_tsub_of_add_eq ?_⟩
  rw [total] at e
  have et : combine pair x y false = x true * y true := by simp [combine, pair, unit]
  rwa [et] at e

/-- Write A and D for the two true masses. The table returns
(A, (1-A)D), selects with yield A+(1-A)D and divides the second
coordinate by exactly that yield. -/
theorem accept_bit {x y : Mass Bool} (hx : massTotal x = 1) (hy : massTotal y = 1) :
    combine accept x y false = x true ∧
    combine accept x y true = (1 - x true) * y true ∧
    massTotal (combine accept x y) = x true + (1 - x true) * y true ∧
    normalizeMass (combine accept x y) true =
      (1 - x true) * y true / (x true + (1 - x true) * y true) := by
  rw [total] at hx hy
  have h₀ : combine accept x y false = x true := by
    simp [combine, accept, unit, ← mul_add, hy]
  have h₁ : combine accept x y true = (1 - x true) * y true := by
    rw [tsub_eq_of_eq_add (by rw [add_comm]; exact hx.symm : 1 = x false + x true)]
    simp [combine, accept, unit]
  have ht : massTotal (combine accept x y) = x true + (1 - x true) * y true := by
    rw [total, h₀, h₁, add_comm]
  exact ⟨h₀, h₁, ht, by rw [normalizeMass, h₁, ht]⟩

end Boolean

end Response.QRS.PaidPath
