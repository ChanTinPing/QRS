module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
@[expose] public section

/-!
# Algebraic decoder for four conditionally independent completions

This file verifies the local decoding identities conditional on the
rank-two critical moment equations. It does not assert those equations
for a random tree or claim identification at unbounded copy number.
-/

namespace Response.QRS.FourDraw

/-- Separate the two normalized contributions to the stationary equation. -/
noncomputable def corner (h : ℝ) : ℝ := h^2/4+3*h-3

noncomputable def parity (h : ℝ) : ℝ := h^2

def equilibrium (ξ h : ℝ) : Prop :=
  h = (1-ξ)*corner h + ξ*parity h

/-- On two nonconstant signed defects, only powers at least two survive
the expansion of the fourth power of the spin of an AND response. -/
theorem corner_spin4 (h : ℝ) :
    (24 : ℝ) * (-1/2)^2 - 32 * (-3/4)^2 + 16 * (-(6+h)/8)^2 = corner h := by
  unfold corner
  ring

/-- The spin of parity multiplies (up to sign), so the fourth-spin defect
is a square of the one-input fourth-spin defect. -/
theorem parity_spin4 (h : ℝ) :
    ((24 : ℝ) * (-1/2) - 32 * (-3/4) + 16 * (-(6+h)/8))^2 = 4 * parity h := by
  unfold parity
  ring

theorem parity_corner_gap (h : ℝ) :
    parity h - corner h = 3*(h-2)^2/4 := by
  unfold parity corner
  ring

theorem equilibrium_lt_two {ξ h : ℝ} (hh : h ≤ 2) (he : equilibrium ξ h) : h < 2 := by
  by_contra! hn
  have : h = 2 := le_antisymm hh hn
  subst h
  unfold equilibrium parity corner at he
  linarith

theorem decoder_denom_pos {ξ h : ℝ} (hh : h ≤ 2) (he : equilibrium ξ h) :
    0 < 3*(h-2)^2/4 := by
  have hne : h-2 ≠ 0 := ne_of_lt (sub_neg.mpr (equilibrium_lt_two hh he))
  positivity

theorem recover_parity {ξ h : ℝ} (hh : h ≤ 2) (he : equilibrium ξ h) :
    ξ = (h-corner h)/(3*(h-2)^2/4) := by
  apply (eq_div_iff (decoder_denom_pos hh he).ne').mpr
  rw [← parity_corner_gap]
  unfold equilibrium at he
  linarith

theorem equilibrium_unique {ξ h k : ℝ} (ξ0 : 0 ≤ ξ) (ξ1 : ξ ≤ 1)
    (h1 : 1 ≤ h) (k1 : 1 ≤ k) (he : equilibrium ξ h) (ke : equilibrium ξ k) :
    h = k := by
  have e : (h-k)*((1-ξ)*((h+k)/4+3)+ξ*(h+k)-1) = 0 := by
    unfold equilibrium parity corner at he ke
    linear_combination ke - he
  have hs : 1 ≤ (1-ξ)*((h+k)/4+3)+ξ*(h+k)-1 := by
    have u := mul_nonneg (sub_nonneg.mpr ξ1) (show 0 ≤ (h+k)/4+3-2 by linarith)
    have v := mul_nonneg ξ0 (show 0 ≤ h+k-2 by linarith)
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (ne_of_gt (by linarith)))

/-- Conditional on the third-copy stationary equation in the consistently
oriented case, the disagreement-weighted mean fixes the OR fraction. -/
theorem recover_or {α a : ℝ}
    (he : 1+a = (1-α)*(1+a)^2 + α*(3-(2-a)^2)) :
    α = ((1+a)^2-(1+a))/((1+a)^2-3+(2-a)^2) := by
  have hs : (3/2 : ℝ) ≤ (1+a)^2-3+(2-a)^2 := by
    nlinarith [sq_nonneg (a-1/2)]
  apply (eq_div_iff (ne_of_gt (by linarith : 0 < (1+a)^2-3+(2-a)^2))).mpr
  linarith


section Uniformity

open Finset
variable {A : Type*} [Fintype A] [Nonempty A]

/-- The conditional probability of disagreement of two completions. -/
noncomputable def chi (q : A → ℝ) : ℝ := 1 - ∑ x, (q x)^2

/-- The slack from the uniform upper envelope is the squared distance
to uniform. No tree or critical-limit assumptions are needed. -/
theorem uniform_gap (q : A → ℝ) (hq : ∑ x, q x = 1) :
    (1 : ℝ) - 1/(Fintype.card A : ℝ) - chi q =
      ∑ x, (q x-1/(Fintype.card A : ℝ))^2 := by
  have hn : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e (x : A) : (q x - 1/(Fintype.card A : ℝ))^2 =
      (q x)^2 - (2/(Fintype.card A : ℝ))*q x + (1/(Fintype.card A : ℝ))^2 := by ring
  simp only [chi, e, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, hq,
    sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

theorem chi_le_uniform (q : A → ℝ) (hq : ∑ x, q x = 1) :
    chi q ≤ 1 - 1/(Fintype.card A : ℝ) := by
  have h := uniform_gap q hq
  linarith [show 0 ≤ ∑ x, (q x - 1/(Fintype.card A : ℝ))^2 from
    sum_nonneg fun x _ => sq_nonneg _]

theorem chi_eq_uniform_iff (q : A → ℝ) (hq : ∑ x, q x = 1) :
    chi q = 1 - 1/(Fintype.card A : ℝ) ↔ ∀ x, q x = 1/(Fintype.card A : ℝ) := by
  constructor
  · intro he
    have hs : ∑ x, (q x - 1/(Fintype.card A : ℝ))^2 = 0 := by
      rw [←uniform_gap q hq, he, sub_self]
    have hz := (sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg (q x-1/(Fintype.card A : ℝ))).mp hs
    exact fun x => sub_eq_zero.mp ((sq_eq_zero_iff).mp (hz x (mem_univ _)))
  · intro he
    have h := uniform_gap q hq
    simp only [he, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), sum_const_zero] at h
    exact (sub_eq_zero.mp h).symm


/-- Keep records by two-draw disagreement. The fourth-draw equality case
is literal uniformity on every positive-mass kept record. The hypothesis
uses the *actual* finite common alphabet size of those records. -/
theorem weighted_uniform_iff {R : Type*} [Fintype R]
    (w : R → ℝ) (q : R → A → ℝ) (hw : ∀ r, 0 ≤ w r)
    (hq : ∀ r, ∑ x, q r x = 1) :
    (∑ r, w r * chi (q r)) = (1 - 1/(Fintype.card A : ℝ)) * ∑ r, w r ↔
      ∀ r, 0 < w r → ∀ x, q r x = 1/(Fintype.card A : ℝ) := by
  let b : ℝ := 1 - 1/(Fintype.card A : ℝ)
  have hle r : 0 ≤ b - chi (q r) := sub_nonneg.mpr (chi_le_uniform _ (hq r))
  have hsum : ∑ r, w r * (b-chi (q r)) =
      b*(∑ r, w r) - ∑ r, w r * chi (q r) := by
    simp only [mul_sub,sum_sub_distrib]
    rw [Finset.sum_congr rfl (fun x _ => mul_comm (w x) b), ←Finset.mul_sum]
  constructor
  · intro hz r hr
    have hzero : ∑ r, w r * (b-chi (q r)) = 0 := by rw [hsum, hz, sub_self]
    have hpt := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hw i) (hle i))).mp
      hzero r (mem_univ _)
    have h := (mul_eq_zero.mp hpt).resolve_left hr.ne'
    exact (chi_eq_uniform_iff _ (hq r)).mp (sub_eq_zero.mp h).symm
  · intro hz
    have hzero (r : R) : w r * (b-chi (q r)) = 0 := by
      rcases (hw r).eq_or_lt with hh | hh
      · rw [←hh,zero_mul]
      · rw [(chi_eq_uniform_iff _ (hq r)).mpr (hz r hh), show b-(1-1/(Fintype.card A : ℝ))=0 from
          sub_self _, mul_zero]
    have e : ∑ r, w r * (b-chi (q r)) = 0 := by simp only [hzero,sum_const_zero]
    exact (sub_eq_zero.mp (hsum.symm.trans e)).symm

end Uniformity

end Response.QRS.FourDraw
