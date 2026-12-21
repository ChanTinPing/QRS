module

public import SATTaggedOffer
public import SATTaggedScalar
public import SATTaggedBox
@[expose] public section

/-! Enclose only ten scalar function evaluations per cell. The
logarithmic mean Ψ receives its continuous value at the zero corner. -/
namespace Response.SATSign.Tagged.Packing
open Real Set Response.SAT
local notation "S" => 1000000000000

structure Tick where
  l : ℕ
  h : ℕ

structure Aux where
  e : Tick
  f : Tick
  g : Tick
  h : Tick
  z : Tick
  j : Tick
  y : Tick
  w : Tick
  v : Tick
  k : Tick
  m : ℕ
  M : ℕ
  U : ℕ
  L : ℕ

def Tick.e (r : Tick) (x : ℕ) (n : ℕ := S) := expCheck x n r.l r.h S 24
def Tick.p (r : Tick) (x : ℕ) := psiCheck x S r.l r.h S 24

theorem Tick.exp {r : Tick} {x : ℕ} (h : r.e x = true) :
    ux r.l ≤ Real.exp (-ux x) ∧ Real.exp (-ux x) ≤ ux r.h := by
  simpa only [ux,neg_div] using exp_valid h

theorem Tick.psi {r : Tick} {x : ℕ} (h : r.p x = true) :
    ux r.l ≤ highBluePsi (ux x) ∧ highBluePsi (ux x) ≤ ux r.h := psi_valid h

def Aux.functions (b : Aux) (o : Offer) :=
  b.e.e o.a && b.f.e o.A && b.g.e (2*o.a-o.t) && b.h.e (2*o.A-o.T) &&
  b.z.e (2*(o.A+o.a)-(o.T+o.t)) (2*S) && b.j.e (o.A-o.t) &&
  b.y.p o.a && b.w.p o.A && b.v.p (o.a-o.T) && b.k.p (o.A-o.t)

def Aux.bounds (b : Aux) (o : Offer) := decide (
    o.a < o.A ∧ 2*o.A ≤ S ∧ o.t ≤ o.a ∧ o.T ≤ o.A ∧
    0 < o.u ∧ o.u ≤ S ∧ o.s ≤ S ∧ o.b ≤ b.w.l ∧
    b.L*b.w.h ≤ b.f.l*b.k.l ∧ b.e.h*b.v.h ≤ b.U*b.y.l ∧
    o.u*o.s + b.U*S ≤ S^2 ∧
    (o.u+b.U ≤ S ∨ o.u*S + 2*b.U*S ≤ S^2 + o.u*b.L + b.U*b.j.l))

theorem ux_nonneg (x : ℕ) : 0 ≤ ux x := by unfold ux;positivity
theorem ux_le {x y : ℕ} (h : x ≤ y) : ux x ≤ ux y :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)
theorem ux_lt {x y : ℕ} (h : x < y) : ux x < ux y :=
  div_lt_div_of_pos_right (Nat.cast_lt.mpr h) (by positivity)

theorem ux_two {x y : ℕ} (h : y ≤ x) : ux (2*x-y) = 2*ux x-ux y := by
  unfold ux
  rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem ux_sub {x y : ℕ} (h : y ≤ x) : ux (x-y) = ux x-ux y := by
  unfold ux
  rw [Nat.cast_sub h,sub_div]

theorem ux_sub_min (x y : ℕ) : ux (x-y) = ux x-min (ux y) (ux x) := by
  rcases le_total y x with h|h
  · rw [min_eq_left (ux_le h),ux_sub h]
  · rw [min_eq_right (ux_le h),sub_self,Nat.sub_eq_zero_of_le h]
    simp [ux]

noncomputable def Aux.tangent (o : Offer) : ℝ := ux o.A + ux o.a - (ux o.T+ux o.t)/2

theorem Aux.z_valid {o : Offer} (ht : o.t ≤ o.a) (hT : o.T ≤ o.A)
    {b : Aux} (h : b.z.e (2*(o.A+o.a)-(o.T+o.t)) (2*S) = true) :
    ux b.z.l ≤ exp (-tangent o) := by
  have h₁ := (exp_valid h).1
  rw [Nat.cast_sub (by omega)] at h₁
  unfold tangent ux
  push_cast at h₁ ⊢
  convert h₁ using 2
  ring_nf

#print axioms Aux.z_valid
end Response.SATSign.Tagged.Packing