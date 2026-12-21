module

public import Response.Cube.Mark
@[expose] public section

noncomputable section
open Set MeasureTheory
namespace Response.Cube.Ideal
open Spine

/-- The terminal continuing child pays for its own row, so each
possible choice of that child is included even at the last step. -/
structure Route (d n m k : ℕ) where
  p : Traced d n m k
  depth : ℕ
  test : Fin d → (row (subtree d n) m).Ω → (iid 3 (subtree d depth).X).Ω
  fresh : ∀ b, Traced.Fresh (A:=iid 3 (subtree d depth).X) p (test b)

namespace Route

def idx {d m : ℕ} (hm : 0 < m) (j : Fin d) : Fin m :=
  if h : j.val < m then ⟨j.val,h⟩ else ⟨0,hm⟩

def flipOf (i a : Fin 3) := decide (a = i.succAbove 0)

def sibOf (i a : Fin 3) := decide (a ≠ i)

theorem chosen : ∀ i a : Fin 3, (if sibOf i a then last i (flipOf i a) else i) = a := by decide

variable {d n m k : ℕ}

def start (d n m : ℕ) (hm : 0 < m) : Route d n (m+1) 0 where
  p := Traced.bottom d n (m+1) (by omega)
  depth := n
  test b x := x (idx (by omega) b)
  fresh b := Traced.bottom_fresh d n m hm _

def next (q : Route d n (d-2) k) (hm : d-2 ≤ m+1)
    (j : Fin (m+1)) (i a : Fin 3) : Route d (n+1) (m+1) (k+1) where
  p := q.p.step hm j i (flipOf i a) (sibOf i a)
  depth := q.depth
  test b x := q.test b (x j i).2
  fresh b := (q.fresh b).step hm j i (flipOf i a) (sibOf i a)

def build (hd : 4 ≤ d) : ∀ {n m k : ℕ}, d-2 ≤ m → k ≤ n → Code d k → Route d n m k
  | _, 0, _, hm, _, _ => False.elim (by omega)
  | n, m+1, 0, hm, _, _ => start d n m (by omega)
  | 0, _+1, _+1, _, hn, _ => False.elim (by omega)
  | n+1, m+1, k+1, hm, hn, code =>
    next (build hd le_rfl (Nat.le_of_succ_le_succ hn) (fun j => code j.succ))
      hm (idx (by omega) (code 0).1) (code 0).2.1 (code 0).2.2

def marked (q : Route d n m k) (t : ℝ) (b : Fin d) :=
  q.p.visits t ∩ q.test b ⁻¹' triple d q.depth t

theorem marked_meas (q : Route d n m k) (t : ℝ) (b : Fin d) :
    MeasurableSet (q.marked t b) := by
  obtain ⟨_,h,_⟩ := q.fresh b
  exact (q.p.visits_meas t).inter ((triple_meas d q.depth t).preimage h.measurable.snd)

theorem marked_mass (q : Route d n m k) {t : ℝ} (ht : 0 ≤ t) (hi : t ≤ 1) (b : Fin d) :
    (row (subtree d n) m).μ.real (q.marked t b) =
      (row (subtree d n) m).μ.real (q.p.visits t) * t^3 :=
  (q.fresh b).mark ht hi

end Route
end Response.Cube.Ideal
