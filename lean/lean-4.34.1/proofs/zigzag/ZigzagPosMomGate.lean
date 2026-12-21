module

public import ZigzagPosMomOmitted
@[expose] public section

/-! An explicit polynomial substitute for the normal limit of XI.
The first cubic separates inputs 2⁻ʳ apart with degree 3ʳ.  The
second cubic then makes the output as close to a sign as needed. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate

def boost (x : ℝ) := 9*x/4-27*x^3/16
def finish (x : ℝ) := (3*x-x^3)/2
def approx (r j : ℕ) (x : ℝ) := ((1+finish^[j] (boost^[r] x))/2)^2

theorem boost_nonneg {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : boost x ∈ Set.Icc (0:ℝ) 1 := by
  have h := show x^2 ≤ 1 from pow_le_one₀ hx.1 hx.2
  unfold boost
  constructor
  · linarith only [hx.1,mul_le_mul_of_nonneg_left h hx.1]
  · linarith only [mul_nonneg (sq_nonneg (3*x-2)) (show 0 ≤ 3*x+4 by linarith [hx.1])]

theorem boost_grow {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : min (1/4:ℝ) (2*x) ≤ boost x := by
  unfold boost
  rcases le_total x (1/3:ℝ) with h|h
  · have a := pow_le_pow_left₀ hx.1 h 2
    exact (min_le_right ..).trans (by linarith only [hx.1,mul_le_mul_of_nonneg_left a hx.1])
  rcases le_total x (1/2:ℝ) with q|q
  · have a := pow_le_pow_left₀ hx.1 q 2
    exact (min_le_left ..).trans (by linarith only [h,mul_le_mul_of_nonneg_left a hx.1])
  have a := show x^2 ≤ 1 from pow_le_one₀ hx.1 hx.2
  exact (min_le_left ..).trans (by linarith only [q,mul_le_mul_of_nonneg_left a hx.1])

theorem boost_iter (r : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    boost^[r] x ∈ Set.Icc (0:ℝ) 1 ∧ min (1/4:ℝ) (2^r*x) ≤ boost^[r] x := by
  induction r with
  | zero =>
    simp only [Function.iterate_zero_apply,pow_zero,one_mul]
    exact ⟨hx,min_le_right ..⟩
  | succ r ih =>
    rw [Function.iterate_succ_apply',pow_succ,mul_right_comm]
    refine ⟨boost_nonneg ih.1,le_trans ?_ (boost_grow ih.1)⟩
    refine le_min (min_le_left ..) ?_
    have hb := ih.2
    rcases le_total (1/4:ℝ) (2^r*x) with h|h
    · rw [min_eq_left h] at hb
      exact (min_le_left ..).trans (by linarith only [hb])
    rw [min_eq_right h] at hb
    exact (min_le_right ..).trans (by linarith only [hb])

theorem finish_step {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    x ≤ finish x ∧ finish x ≤ 1 ∧ ((1/4:ℝ) ≤ x → 1-finish x ≤ 0.9*(1-x)) := by
  have a := show x^2 ≤ 1 from pow_le_one₀ hx.1 hx.2
  unfold finish
  refine ⟨?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left a hx.1]
  · linarith only [mul_nonneg (sq_nonneg (1-x)) (show 0 ≤ x+2 by linarith [hx.1])]
  · intro h
    linarith only [hx.2,mul_nonneg (sub_nonneg.mpr hx.2) (sq_nonneg x),
      mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hx.2)]

theorem finish_iter (j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    finish^[j] x ∈ Set.Icc x 1 ∧ ((1/4:ℝ) ≤ x → 1-finish^[j] x ≤ 0.9^j) := by
  induction j with
  | zero =>
    simp only [Function.iterate_zero_apply,pow_zero]
    exact ⟨⟨le_rfl,hx.2⟩,fun _ => by linarith [hx.1]⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply',pow_succ]
    obtain ⟨a,b,c⟩ := finish_step (x:=finish^[j] x) ⟨hx.1.trans ih.1.1,ih.1.2⟩
    exact ⟨⟨ih.1.1.trans a,b⟩,fun h => (c (h.trans ih.1.1)).trans (by linarith only [ih.2 h])⟩

theorem odd_iter (r j : ℕ) (x : ℝ) :
    finish^[j] (boost^[r] (-x)) = -(finish^[j] (boost^[r] x)) := by
  have a : boost^[r] (-x) = -boost^[r] x := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
      unfold boost
      ring
  rw [a]
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    unfold finish
    ring

#print axioms boost_iter
#print axioms finish_iter
end CountGate

end Response.Zigzag.Replica.FibreRepair
