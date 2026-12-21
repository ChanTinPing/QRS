module

public import CriticalQueryTrueResidualForestMessage
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

def ForestShape.width : ForestShape → ℕ
  | .nil => 0
  | .cons _ s => s.width+1

def ForestShape.mass : ForestShape → ℕ
  | .nil => 0
  | .cons c s => 1+c.mass+s.mass

/-- Exact rooted graph-hom count as a finite sum-product with adjacency entries
zero or one. The same recursion accepts weighted symmetric hosts. -/
def forestHostHom (H : Finset X) (A : X → X → ℝ) :
    ForestShape → X → ℝ
  | .nil => fun _ => 1
  | .cons c s => fun x =>
      (∑ y ∈ H, A x y * forestHostHom H A c y) * forestHostHom H A s x

def forestHostDegree (H : Finset X) (A : X → X → ℝ) (x : X) : ℝ := ∑ y ∈ H, A x y

def forestHostTransition (H : Finset X) (A : X → X → ℝ) (x y : X) : ℝ :=
  A x y / forestHostDegree H A x

/-- Tracking D-normalization with k children requires its own field
(degree/D)^k. A single degree factor at every vertex would be wrong. -/
theorem forest_host_hom_normalized (H : Finset X) (A : X → X → ℝ) (D : ℝ) (hD : D ≠ 0)
    (hd : ∀ x ∈ H, forestHostDegree H A x ≠ 0) (t : ForestShape) (x : X) (hx : x ∈ H) :
    forestHostHom H A t x = D ^ t.mass *
      (forestHostDegree H A x / D) ^ t.width *
      forestRaw H (forestHostTransition H A)
        (fun t y => (forestHostDegree H A y / D) ^ t.width) t x := by
  induction t generalizing x with
  | nil => simp [forestHostHom, forestRaw, ForestShape.width, ForestShape.mass]
  | cons c s hc hs =>
    let P := forestHostTransition H A
    let w := fun (t : ForestShape) y => (forestHostDegree H A y / D) ^ t.width
    let z := forestHostDegree H A x
    have hz := hd x hx
    have he : (∑ y ∈ H, A x y * forestHostHom H A c y) =
        z * D ^ c.mass * forestExpect H (P x) (fun y => w c y * forestRaw H P w c y) := by
      unfold forestExpect
      rw [mul_sum]
      apply sum_congr rfl
      intro y hy
      rw [hc y hy]
      change _ = z * D ^ c.mass * ((A x y / z) * _)
      have hcancel : z * (A x y / z) = A x y := by field_simp [show z ≠ 0 from hz]
      calc
        _ = (z * (A x y / z)) * (D ^ c.mass * (w c y * forestRaw H P w c y)) := by rw [hcancel]; simp [w, P, mul_assoc]
        _ = _ := by ring
    change (∑ y ∈ H, A x y * forestHostHom H A c y) * forestHostHom H A s x =
      D ^ (1+c.mass+s.mass) * (z / D) ^ (s.width+1) *
      (forestExpect H (P x) (fun y => w c y * forestRaw H P w c y) * forestRaw H P w s x)
    rw [he, hs x hx, pow_add D, pow_add D, pow_one, pow_succ]
    have hcancel : D * (z / D) = z := by field_simp
    change _ = D * D ^ c.mass * D ^ s.mass * ((z / D) ^ s.width * (z / D)) *
      (forestExpect H (P x) (fun y => w c y * forestRaw H P w c y) * forestRaw H P w s x)
    calc
      _ = (D * (z / D)) * D ^ c.mass * D ^ s.mass * (z / D) ^ s.width *
          (forestExpect H (P x) (fun y => w c y * forestRaw H P w c y) * forestRaw H P w s x) := by
        rw [hcancel]
        change _ * (D ^ s.mass * _ * forestRaw H P w s x) = _
        ring
      _ = _ := by ring

end
end JSP960.CriticalQuery.FixedSample
