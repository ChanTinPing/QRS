module

public import Response.Regular.Arithmetic
public import Mathlib.Tactic.FieldSimp
@[expose] public section

open Polynomial
noncomputable section
namespace Response.Regular

/-- Probability all r designated colours have been hit in j independent inputs,
with each designated colour having probability p in an input. -/
def hit (p : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | _ + 1, 0 => 0
  | r+1, j+1 => (1 - (r+1 : ℝ)*p) * hit p (r+1) j + (r+1 : ℝ)*p * hit p r j

def Z (p : ℝ) (k j : ℕ) := 1 - hit p k j
def Y (p : ℝ) (k j : ℕ) := Z p k j - k * (hit p (k-1) j - hit p k j)
def q (p : ℝ) (k : ℕ) := 1 - k*p^2

theorem hit_scale {u : ℝ} (hu : u ≠ 0) (r j : ℕ) :
    u^j * hit u⁻¹ r j = r.factorial * aeval u (cover r j) := by
  induction j generalizing r with
  | zero => cases r <;> simp [hit, cover]
  | succ j ih =>
    cases r with
    | zero => simp [hit, cover]
    | succ r =>
      rw [hit, cover, pow_succ]
      simp only [map_add, map_mul, map_sub, aeval_C, aeval_X, algebraMap_int_eq,
        Int.coe_castRingHom, Int.cast_natCast, Int.cast_one]
      calc
        _ = (u - (r+1:ℝ)) * (u^j * hit u⁻¹ (r+1) j) +
            (r+1:ℝ) * (u^j * hit u⁻¹ r j) := by field_simp
        _ = _ := by rw [ih, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; ring

theorem scale {u : ℝ} (hu : u ≠ 0) (r j : ℕ) :
    miss r j u = u^j * Z u⁻¹ r j := by
  rw [miss, Z, mul_sub, mul_one, hit_scale hu]

theorem step (p : ℝ) (m n : ℕ) :
    Z p (m+1) (n+1) = Z p (m+1) n - p * (Z p (m+1) n - Y p (m+1) n) := by
  simp only [Y, Z, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, hit]
  ring

/-- The sign test in equation (3) is strict at every solution of (2)
with positive hard mass. This does not require a bound on the size of p. -/
theorem strict_sign {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {p : ℝ} (hp : p ≠ 0)
    (h : (1 - (m+1:ℝ)*p) * Z p (m+1) n = Y p (m+1) n) :
    Z p (m+1) (n+1)^2 ≠ q p (m+1) ^ (n+1) := by
  have hs : Z p (m+1) (n+1) = q p (m+1) * Z p (m+1) n := by
    rw [step, ← h, q, Nat.cast_add, Nat.cast_one]; ring
  have hq : p⁻¹^2 - (m+1:ℝ) = p⁻¹^2 * q p (m+1) := by
    rw [q, Nat.cast_add, Nat.cast_one]; field_simp
  have hu := inv_ne_zero hp
  apply mt _ (nonzero hm hn (u := p⁻¹) (by
    rw [scale hu, scale hu, inv_inv, hs, hq, pow_succ]; ring))
  intro he
  rw [scale hu, inv_inv, mul_pow, he, hq, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (n+1)]

end Response.Regular
