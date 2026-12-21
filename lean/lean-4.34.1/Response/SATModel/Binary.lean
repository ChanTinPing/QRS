module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Binary packing of nonnegative moments

For each x in [0,1], place a downward fixed-point approximation
to x^(2^j) at digit 2^j of the j-th factor. The product contains
all 2^d moments, with separate, known denominators. Integer addition
is linear until a carry; one common row-mass bound prevents carries.

This file treats a single row. The averaging theorem is in Packed.
-/
namespace Response.SATModel.Pack
open Finset

structure Below (x a e : ℝ) : Prop where
  low : 0 ≤ a
  under : a ≤ x
  up : x ≤ 1
  cost : x-a ≤ e

variable {x y a b e f : ℝ} {q u : ℕ}

theorem Below.times (ha : Below x a e) (hb : Below y b f) :
    Below (x*y) (a*b) (e+f) := by
  have hx := ha.low.trans ha.under
  have hy := hb.low.trans hb.under
  refine ⟨mul_nonneg ha.low hb.low,mul_le_mul ha.under hb.under hb.low hx,
    (mul_le_mul_of_nonneg_right ha.up hy).trans (by simpa using hb.up),?_⟩
  have hx' := mul_le_mul_of_nonneg_right (hb.under.trans hb.up) (sub_nonneg.mpr ha.under)
  have hy' := mul_le_mul_of_nonneg_right ha.up (sub_nonneg.mpr hb.under)
  linarith only [ha.cost,hb.cost,hx',hy']

theorem Below.weaken (ha : Below x a e) (hef : e ≤ f) : Below x a f :=
  ⟨ha.low,ha.under,ha.up,ha.cost.trans hef⟩

theorem Below.indirect (ha : Below x a e) (hb : Below a b f) : Below x b (e+f) :=
  ⟨hb.low,hb.under.trans ha.under,ha.up,by linarith only [ha.cost,hb.cost]⟩

theorem Below.floor (hq : 0 < q) {v w : ℕ} (hw : 0 < w) (h1 : x ≤ 1)
    (he : (q:ℝ)*x = (v:ℝ)/w) : Below x (((v/w:ℕ):ℝ)/q) (1/(q:ℝ)) := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have hq' : (0:ℝ) < w := by exact_mod_cast hw
  have h₁ : ((v/w:ℕ):ℝ)*w ≤ v := by exact_mod_cast Nat.div_mul_le_self v w
  have h₂ : (v:ℝ) < w * (((v/w:ℕ):ℝ)+1) := by exact_mod_cast Nat.lt_mul_div_succ v hw
  rw [eq_div_iff hq'.ne'] at he
  refine ⟨by positivity,?_,h1,?_⟩
  · apply (div_le_iff₀ hp).mpr
    apply (mul_le_mul_iff_left₀ hq').mp
    linarith only [he,h₁]
  rw [sub_le_iff_le_add,←add_div]
  apply (le_div_iff₀ hp).mpr
  apply (mul_le_mul_iff_left₀ hq').mp
  linarith only [he,h₂]

def square (q u : ℕ) : ℕ := u*u/q

def step (q u : ℕ) : ℕ → ℕ
  | 0 => u
  | k+1 => square q (step q u k)

theorem Below.step (hq : 0 < q) (hu : Below x ((u:ℝ)/q) (1/(q:ℝ))) (k : ℕ) :
    Below (x^(2^k)) (((Pack.step q u k):ℝ)/q) ((2*(2:ℝ)^k-1)/q) := by
  induction k with
  | zero => norm_num [Pack.step];simpa using hu
  | succ k ih =>
    have h₂ := ih.times ih
    rw [pow_succ,pow_mul,sq,Pack.step,square]
    have hp : (0:ℝ) < q := by exact_mod_cast hq
    have h := Below.floor hq (v := Pack.step q u k * Pack.step q u k) hq (h₂.under.trans h₂.up)
      (by push_cast; field_simp)
    apply (h₂.indirect h).weaken
    exact le_of_eq (by ring)

def digits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1,k => if k<2^d then digits d k else digits d (k-2^d)+1

def draw (q u : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d+1,k => if k<2^d then draw q u d k else draw q u d (k-2^d) * step q u d

def deck (q B u : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => deck q B u d * (1 + step q u d * B^(2^d))

theorem digits_le (d k : ℕ) : digits d k ≤ d := by
  induction d generalizing k with
  | zero => simp [digits]
  | succ d ih => rw [digits];split <;> [exact (ih _).trans (Nat.le_succ _);exact Nat.succ_le_succ (ih _)]

theorem deck_eq (q B u d : ℕ) :
    deck q B u d = ∑ k ∈ range (2^d),draw q u d k * B^k := by
  induction d with
  | zero => simp [deck,draw]
  | succ d ih =>
    rw [deck,mul_add,mul_one,ih,sum_mul,show 2^(d+1)=2^d+2^d by rw [pow_succ,mul_two],sum_range_add]
    congr 1
    · exact sum_congr rfl (fun i hi => by rw [draw,ite_eq_left (mem_range.mp hi)])
    apply sum_congr rfl
    intro i _
    rw [draw,ite_eq_right (not_lt.mpr (Nat.le_add_right ..)),Nat.add_sub_cancel_left,pow_add]
    ring

theorem Below.draw (hq : 0 < q) (hu : Below x ((u:ℝ)/q) (1/(q:ℝ))) (d k : ℕ) (hk : k < 2^d) :
    Below (x^k) (((Pack.draw q u d k):ℝ) / (q:ℝ)^(digits d k)) (2*(k:ℝ)/q) := by
  induction d generalizing k with
  | zero =>
    have : k=0 := by simpa using hk
    subst k
    constructor <;> norm_num [Pack.draw,digits]
  | succ d ih =>
    rw [Pack.draw,digits]
    by_cases he : k<2^d
    · rw [ite_eq_left he,ite_eq_left he]
      exact ih _ he
    rw [ite_eq_right he,ite_eq_right he]
    have hek := not_lt.mp he
    have h₁ := ih (k-2^d) (by rw [pow_succ,mul_two] at hk;omega)
    have h₂ := h₁.times (hu.step hq d)
    rw [←pow_add,Nat.sub_add_cancel hek,div_mul_div_comm,←pow_succ] at h₂
    rw [Nat.cast_mul]
    apply h₂.weaken
    rw [Nat.cast_sub hek,Nat.cast_pow,Nat.cast_ofNat,←add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith

#print axioms Below.draw
#print axioms deck_eq
end Response.SATModel.Pack
