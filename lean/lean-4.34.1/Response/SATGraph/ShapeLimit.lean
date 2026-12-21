module

public import Response.SATGraph.Occupancy
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section

/-!
# From signed slot occupancy to Poisson shapes

Use only the zero shape and the finite detailed-balance equation. The
same argument works for arbitrary converging sequences of clause densities.
-/

open scoped Classical Topology
open Finset Filter Real Response.SATModel
noncomputable section
namespace Response.SATGraph

def shapeLaw (α : ℝ) (a : Shape) :=
  poissonWeight (3*α/2) (a false) * poissonWeight (3*α/2) (a true)

theorem shapeLaw_zero (α : ℝ) : shapeLaw α 0 = exp (-3*α) := by
  simp [shapeLaw,poissonWeight,← exp_add]
  ring_nf

theorem shapeLaw_bump (α : ℝ) (a : Shape) (b : Bool) :
    shapeLaw α (bump a b) * ((a b:ℝ)+1) = shapeLaw α a * (3*α/2) := by
  have h := poisson_succ (3*α/2) (a b)
  rw [Nat.cast_succ] at h
  cases b
  · simp only [shapeLaw,bump,ite_true,Bool.false_eq_true,ite_false,add_zero]
    rw [mul_right_comm,h]
    ring
  · simp only [shapeLaw,bump,ite_true,Bool.true_eq_false,ite_false,add_zero]
    rw [mul_assoc,h]
    ring

theorem shape_induct (P : Shape → Prop) (h : P 0)
    (k : ∀ a b, P a → P (bump a b)) (a : Shape) : P a := by
  induction ha : degree a using Nat.strong_induction_on generalizing a with
  | ind d ih =>
    by_cases hz : a = 0
    · exact hz.symm ▸ h
    have hb : ∃ b, a b ≠ 0 := by
      by_contra! h'
      exact hz (funext h')
    obtain ⟨b,hb⟩ := hb
    let z : Shape := fun t => a t - if b = t then 1 else 0
    have he : bump z b = a := by
      ext t
      by_cases ht : b = t
      · subst t; simp [bump,z]; omega
      · simp [bump,z,ht]
    have hd := degree_bump z b
    rw [he,ha] at hd
    rw [← he]
    exact k z b (ih (degree z) (by omega) z rfl)

variable {N M : ℕ → ℕ} {α : ℝ}

private theorem zero_bounds {n m : ℕ} (hn : 1 < (n:ℝ)) :
    exp (-3*((m:ℝ)/n) / (1-1/(n:ℝ))) ≤ (1-1/(n:ℝ))^(3*m) ∧
    (1-1/(n:ℝ))^(3*m) ≤ exp (-3*((m:ℝ)/n)) := by
  have h : (0:ℝ) < n := by linarith
  let x := 1 - 1/(n:ℝ)
  have hx : 0 < x := sub_pos.mpr ((div_lt_one h).mpr hn)
  have hb : - (1/(n:ℝ))/x ≤ log x := by
    have he := log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [log_inv] at he
    have ht : x⁻¹ - 1 = (1/(n:ℝ))/x := by
      rw [inv_eq_one_div,div_sub_one hx.ne']
      simp [x]
    rw [ht] at he
    rw [neg_div]
    linarith
  have hu : log x ≤ -(1/(n:ℝ)) := by
    simpa [x] using log_le_sub_one_of_pos hx
  have he : x^(3*m) = exp ((↑(3*m):ℝ)*log x) := by rw [← log_pow, exp_log (pow_pos hx _)]
  change exp _ ≤ x^(3*m) ∧ x^(3*m) ≤ exp _
  rw [he,exp_le_exp,exp_le_exp]
  push_cast
  constructor
  · convert mul_le_mul_of_nonneg_left hb (show 0 ≤ 3*(m:ℝ) by positivity) using 1
    ring
  · convert mul_le_mul_of_nonneg_left hu (show 0 ≤ 3*(m:ℝ) by positivity) using 1
    ring

theorem zero_limit (hN : Tendsto N atTop atTop)
    (hM : Tendsto (fun i => (M i:ℝ)/N i) atTop (𝓝 α)) :
    Tendsto (fun i => (1-1/(N i:ℝ))^(3*M i)) atTop (𝓝 (exp (-3*α))) := by
  have h : Tendsto (fun i => (N i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have he := (tendsto_const_nhds (x := (-3:ℝ))).mul hM
  have hx := (tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop h)
  rw [sub_zero] at hx
  have hl := Real.continuous_exp.continuousAt.tendsto.comp (he.div hx one_ne_zero)
  rw [div_one] at hl
  have hb := (h.eventually (eventually_gt_atTop 1)).mono fun i hi =>
    zero_bounds (m := M i) hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl
    (Real.continuous_exp.continuousAt.tendsto.comp he)
    (hb.mono fun _ hi => hi.1) (hb.mono fun _ hi => hi.2)

theorem occupancy_limit [∀ i, NeZero (N i)] (hα : 0 < α)
    (hN : Tendsto N atTop atTop)
    (hM : Tendsto (fun i => (M i:ℝ)/N i) atTop (𝓝 α)) (a : Shape) :
    Tendsto (fun i => shapeMass (N i) (M i) a) atTop (𝓝 (shapeLaw α a)) := by
  induction a using shape_induct with
  | h =>
    simp_rw [shapeLaw_zero,shapeMass_zero]
    exact zero_limit hN hM
  | k a b ih =>
    have h : Tendsto (fun i => (N i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
    have hv := ((tendsto_const_nhds (x := (3:ℝ))).mul hM).sub
      ((tendsto_const_nhds (x := (degree a:ℝ))).div_atTop h)
    have hx := (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop h)
    rw [sub_zero] at hx hv
    let c := 2*((a b:ℝ)+1)
    have hc : 0 < c := by unfold c; positivity
    have he := (ih.mul hv).div ((tendsto_const_nhds (x := c)).mul hx)
      (ne_of_gt (mul_pos hc zero_lt_one))
    rw [show shapeLaw α a * (3*α) / (c*1) = shapeLaw α (bump a b) by
      rw [div_eq_iff (by positivity)]
      unfold c
      linarith [shapeLaw_bump α a b]] at he
    apply he.congr'
    filter_upwards [hv.eventually (lt_mem_nhds (show 0 < 3*α by positivity)),
      h.eventually (eventually_gt_atTop 1)] with i hi hn
    have hn' : 0 < (N i:ℝ) := by linarith
    have hk : degree a < 3*M i := by
      change 0 < 3*((M i:ℝ)/N i) - degree a / (N i:ℝ) at hi
      field_simp at hi
      exact_mod_cast (show (degree a:ℝ) < 3*M i by linarith)
    have hh := shapeMass_step (n := N i) a b hk
    rw [Nat.cast_sub hk.le,Nat.cast_mul,Nat.cast_ofNat] at hh
    change shapeMass (N i) (M i) a * (3*((M i:ℝ)/N i)-degree a / (N i:ℝ)) /
      (c*(1-1/(N i:ℝ))) = _
    have ht : 0 < 1-1/(N i:ℝ) := sub_pos.mpr ((div_lt_one hn').mpr hn)
    rw [div_eq_iff (by positivity)]
    unfold c
    field_simp at hh ⊢
    linarith

def shapePair : ℕ × ℕ ≃ Shape where
  toFun v b := if b then v.2 else v.1
  invFun a := (a false,a true)
  left_inv := by intro v; simp
  right_inv := by intro a; funext b; cases b <;> simp

set_option maxHeartbeats 600000 in
theorem socket_total (hα : 0 ≤ α) :
    HasSum (fun a => (degree a:ℝ) * shapeLaw α a) (3*α) := by
  let d := 3*α/2
  have hd : 0 ≤ d := by unfold d; positivity
  have hp := poisson_total hd
  have hm := poisson_first hd
  have hp' : 0 ≤ poissonWeight d := poisson_nonneg hd
  have hm' : 0 ≤ (fun k => poissonWeight d k * (k:ℝ)) :=
    fun k => mul_nonneg (poisson_nonneg hd _) (Nat.cast_nonneg k)
  have h1 := hm.mul hp (hm.summable.mul_of_nonneg hp.summable hm' hp')
  have h2 := hp.mul hm (hp.summable.mul_of_nonneg hm.summable hp' hm')
  have h := h1.add h2
  rw [show d*1 + 1*d = 3*α by unfold d; ring] at h
  apply shapePair.hasSum_iff.mp
  apply h.congr_fun
  intro x
  simp [degree,shapePair,shapeLaw,d]
  ring

end Response.SATGraph
