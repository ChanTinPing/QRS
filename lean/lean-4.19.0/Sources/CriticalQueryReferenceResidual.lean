module

public import CriticalQueryHellingerProjection
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section

/-!
# Exact deferred iid edge probabilities for a fine reference history
Exposed edge labels need not be deterministic beforehand. For every fixed
fine transcript, if its likelihood uses only the exposed coordinates, the
joint conditional law on the untouched coordinates is their original iid
law. The graph corollary excludes all discovered labels, not just processed
ones: surplus tagging may touch two active discovered labels.
-/
namespace JSP960.CriticalQuery.Reference
open Finset Predictable
noncomputable section
variable {E V : Type*} [Fintype E] [DecidableEq E]

def bernWeight (q : ℝ) (x : Bool) := if x then q else 1-q

def bitField (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : FiniteLaw (E → Bool) where
  mass w := ∏ e, bernWeight q (w e)
  nonneg w := prod_nonneg (fun e _ => by cases w e <;> simp [bernWeight,hq0,hq1])
  total := by
    rw [← Fintype.piFinset_univ, sum_prod_piFinset]
    simp [bernWeight,Fintype.sum_bool]

def split (P : E → Prop) [DecidablePred P] :
    (E → Bool) ≃ (({e // P e} → Bool) × ({e // ¬P e} → Bool)) where
  toFun w := (fun e => w e.1, fun e => w e.1)
  invFun w := fun e => if h : P e then w.1 ⟨e,h⟩ else w.2 ⟨e,h⟩
  left_inv w := by funext e; by_cases h : P e <;> simp [h]
  right_inv z := by
    apply Prod.ext <;> funext e
    · simp [e.2]
    · simp [e.2]

theorem split_mass (P : E → Prop) [DecidablePred P] (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (w : E → Bool) :
    (bitField q hq0 hq1).mass w =
      (bitField q hq0 hq1).mass (split P w).1 *
        (bitField q hq0 hq1).mass (split P w).2 := by
  classical
  let e := Equiv.sumCompl P
  have h := Fintype.prod_equiv e (fun z => bernWeight q (w (e z)))
    (fun z => bernWeight q (w z)) (fun _ => rfl)
  rw [Fintype.prod_sum_type] at h
  simp only [e,Equiv.sumCompl_apply_inl,Equiv.sumCompl_apply_inr] at h
  exact h.symm

/-- Given any fixed transcript likelihood f supported on the exposed
coordinates, the unqueried vector's normalized mass is exactly iid. This
allows randomized root selections that multiply the fine transcript by a
constant, not calls that secretly inspect a future unqueried edge. -/
theorem residual_conditional (P : E → Prop) [DecidablePred P]
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (f : ({e // P e} → Bool) → ℝ)
    (y : {e // ¬P e} → Bool)
    (hp : (∑ x, (bitField q hq0 hq1).mass x * f x) ≠ 0) :
    (∑ w, if (split P w).2 = y then (bitField q hq0 hq1).mass w * f (split P w).1 else 0) /
      (∑ w, (bitField q hq0 hq1).mass w * f (split P w).1) =
      (bitField q hq0 hq1).mass y := by
  classical
  let X := {e // P e} → Bool
  let Y := {e // ¬P e} → Bool
  let p : FiniteLaw X := bitField q hq0 hq1
  let r : FiniteLaw Y := bitField q hq0 hq1
  have hnum :
      (∑ w, if (split P w).2 = y then (bitField q hq0 hq1).mass w * f (split P w).1 else 0) =
        (∑ x, p.mass x * f x) * r.mass y := by
    have hh := Fintype.sum_equiv (split P)
       (fun w => if (split P w).2 = y then (bitField q hq0 hq1).mass w * f (split P w).1 else 0)
       (fun z => if z.2=y then p.mass z.1 * r.mass z.2 * f z.1 else 0)
       (fun w => by simp only [split_mass P q hq0 hq1,p,r])
    rw [hh,Fintype.sum_prod_type,sum_mul]
    apply sum_congr rfl
    intro x _
    change (∑ z, if z = y then p.mass x * r.mass z * f x else 0) = _
    rw [sum_ite_eq' _ _ _]
    simp only [mem_univ,if_true]
    ring
  have hden :
      (∑ w, (bitField q hq0 hq1).mass w * f (split P w).1) = ∑ x, p.mass x * f x := by
    have hh := Fintype.sum_equiv (split P) (fun w => (bitField q hq0 hq1).mass w * f (split P w).1)
       (fun z => p.mass z.1 * r.mass z.2 * f z.1)
       (fun w => by simp only [split_mass P q hq0 hq1,p,r])
    rw [hh,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    change (∑ z, p.mass x * r.mass z * f x) = _
    rw [← sum_mul,← mul_sum,r.total,mul_one]
  rw [hnum,hden,mul_div_cancel_left₀ _ hp]

omit [Fintype E] [DecidableEq E] in
/-- At each exposure in the reference BFS at least one queried endpoint was
already discovered (the processed parent or an endpoint of a surplus tag).
If final discovered vertices contain all these witnessed discoveries,
no edge inside the genuinely undiscovered remainder has been queried. -/
theorem both_unseen_not_exposed [DecidableEq V] (endpoints : E → V × V)
    (read : Finset E) (discovered : Finset V)
    (hr : ∀ e ∈ read, (endpoints e).1 ∈ discovered ∨ (endpoints e).2 ∈ discovered)
    (e : E) (ha : (endpoints e).1 ∉ discovered) (hb : (endpoints e).2 ∉ discovered) :
    e ∉ read := fun he => (hr e he).elim ha hb

#print axioms residual_conditional
#print axioms both_unseen_not_exposed
end
end JSP960.CriticalQuery.Reference

