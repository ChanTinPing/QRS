module

public import SATTaggedHorner
public import SATTaggedEnvelop
@[expose] public section

/-! The three Horner columns are exactly the monomial classes needed
in the calibrated-envelope integral. -/
noncomputable section
namespace Response.SATSign.Tagged.Packing
open Set Finset

def coeff (L : List Nat) (j : Nat) := (L.getD j 0 : ℝ)

theorem terms (x : ℝ) (L : List Nat) :
    evalAt x L = ∑ j ∈ range L.length, coeff L j * x^j := by
  induction L with
  | nil => simp [evalAt]
  | cons v L ih =>
    rw [evalAt,ih,List.length_cons,sum_range_succ',mul_sum]
    have hc : coeff (v::L) 0 = v := rfl
    rw [hc,pow_zero,mul_one,add_comm]
    apply congrArg (· + (v:ℝ))
    refine sum_congr rfl fun j _ => ?_
    have he : coeff (v::L) (j+1) = coeff L j := rfl
    rw [he,pow_succ]
    ring

def term (y : ℝ) (W : List Nat) :=
  y^2 * evalAt (1-y^2) (0::W)

theorem term_eq (y : ℝ) (W : List Nat) {r : ℕ} (hr : W.length = r) :
    term y W = ∑ i ∈ range r, coeff W i * nodeWeight (i+1) y := by
  rw [term,evalAt,terms,hr,Nat.cast_zero,zero_add,mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold nodeWeight
  rw [pow_succ]
  ring

theorem term_nn (W : List Nat) (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
    0 ≤ term y W := by
  have hg : 0 ≤ 1-y^2 := sub_nonneg.2 (pow_le_one₀ hy.1 hy.2)
  rw [term_eq _ _ rfl]
  refine sum_nonneg fun i _ => ?_
  unfold nodeWeight coeff
  positivity

def column (W : List Nat) (d S : ℝ) (j : Nat) :=
  d * (coeff W j/S)

theorem node_eq (A B C : List Nat) (r : ℕ) (P K : ℝ → ℝ)
    (ha : A.length = r) (hb : B.length = r) (hc : C.length = r)
    (x y d S : ℝ) :
    envelope P K (column A d S) (column B d S) (column C d S) r x y =
      P (1-x) + d*(term y A/S + term y B/S*K (1-x) - term y C/S*(1-x)^2) := by
  rw [envelope,term_eq y A ha,term_eq y B hb,term_eq y C hc]
  simp only [sum_div, sum_mul,← sum_add_distrib,← sum_sub_distrib, mul_sum]
  apply congrArg (P (1-x)+·)
  refine sum_congr rfl fun j _ => ?_
  unfold column
  ring

#print axioms node_eq
end Response.SATSign.Tagged.Packing
