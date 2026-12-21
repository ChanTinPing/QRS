module

public import Response.SATModel.Samples
@[expose] public section

/-!
Three warning coefficients: a one-sided prefix certificate.
The discarded terms are natural numbers; in particular we keep the square
of the total mass 10^18, NOT the smaller mass of the first 27 atoms.
-/

namespace Response.SATSign.Warning3
open Response.SATModel.Field.Mesh

def rowScale : ℕ := 10000

def units : ℕ → ℕ
  | 1 => 505
  | 2 => 263
  | 3 => 161
  | _ => 0

def kUnits (t : ℕ) : ℤ := units t

def productDown (m : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | n+1, a => productDown m n (a*m/100000)

def entry (t : ℕ) (p q : ℕ × ℕ) : ℕ :=
  let x := 31^p.1
  let y := 32^p.1
  let z := 31^q.1
  let w := 32^q.1
  let d := x*w+(y-x)*z
  p.2*q.2*productDown (100000*(x*(w-z))/d) t (100000*(x*z)/d)

def pairSum {α : Type*} (f : α → α → ℕ) (l : List α) : ℕ :=
  (l.map fun a => (l.map (f a)).sum).sum

theorem pairSum_append {α : Type*} (f : α → α → ℕ) (l r : List α) :
    pairSum f l ≤ pairSum f (l ++ r) := by
  unfold pairSum
  rw [List.map_append, List.sum_append]
  refine Nat.le_trans ?_ (Nat.le_add_right _ _)
  simp only [List.map_append,List.sum_append]
  suffices ∀ z : List α, (z.map fun a => (l.map (f a)).sum).sum ≤
      (z.map fun a => (l.map (f a)).sum + (r.map (f a)).sum).sum from this l
  intro z
  induction z with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (Nat.le_add_right _ _) ih

theorem prefix_lower {α : Type*} (f : α → α → ℕ) (l : List α) (n : ℕ) :
    pairSum f (l.take n) ≤ pairSum f l := by
  simpa only [List.take_append_drop] using pairSum_append f (l.take n) (l.drop n)

def checkAt (t : ℕ) : Prop :=
  (1000 * units t + 259) * 10^34 ≤ pairSum (entry t) (small.take 27)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem exact1 : checkAt 1 := by unfold checkAt; decide +kernel
theorem exact2 : checkAt 2 := by unfold checkAt; decide +kernel
theorem exact3 : checkAt 3 := by unfold checkAt; decide +kernel

theorem full_lower (t : ℕ) (ht : 1 ≤ t) (hu : t ≤ 3) :
    (1000 * units t + 259) * 10^34 ≤ pairSum (entry t) small := by
  apply Nat.le_trans _ (prefix_lower _ _ 27)
  change checkAt t
  interval_cases t
  · exact exact1
  · exact exact2
  · exact exact3

#print axioms full_lower
end Response.SATSign.Warning3
