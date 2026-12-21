module

public import TrueFourCycleIndependentOffFreshFiniteRelativeLinkPowers
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix
open scoped Classical BigOperators Matrix
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem off_fresh_finite_row_upper_pow (δ : ℝ) (hδ : 0≤δ) (t : ℕ) :
    (t:ℝ)*δ≤1/2 → (1+δ)^t≤1/(1-(t:ℝ)*δ) := by
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    push_cast at ht ⊢
    have ht' : (t:ℝ)*δ≤1/2 := by nlinarith only [ht,hδ]
    have h0 : 0<1-(t:ℝ)*δ := by linarith
    have h1 : 0<1-((t:ℝ)+1)*δ := by linarith
    rw [pow_succ]
    refine (mul_le_mul_of_nonneg_right (ih ht') (by positivity)).trans ?_
    rw [div_mul_eq_mul_div,one_mul]
    apply (div_le_div_iff₀ h0 h1).mpr
    nlinarith only [sq_nonneg δ,mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) (sq_nonneg δ)]

theorem off_fresh_finite_row_lower_pow (δ : ℝ) (_hδ : 0≤δ) (hδ1 : δ≤1) (t : ℕ) :
    1-(t:ℝ)*δ≤(1-δ)^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ]
    push_cast
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hδ1))
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) (sq_nonneg δ)]

/-- Uniform row-volume error for all powers through R. Already at
fixed endpoint precision its small parameter is Rδ, rather than
the slow spectral decay q. -/
theorem off_fresh_finite_link_row_volume
    (B : Matrix I I ℝ) (δ : ℝ) (hδ : 0≤δ) (hδ1 : δ≤1)
    (R : ℕ) (hR : (R:ℝ)*δ≤1/2)
    (hP : ∀ t x y,0≤(B^t) x y)
    (h1 : ∀ x, |(∑ y,B x y)-1|≤δ) :
    ∀ t≤R,∀ x, |(∑ y,(B^t) x y)-1|≤2*(R:ℝ)*δ := by
  have hPow := off_fresh_frozen_link_row_power (fun t=>B^t) (1-δ) (1+δ)
    (sub_nonneg.mpr hδ1) (by positivity) hP (by intro x; simp [Matrix.one_apply])
    (fun x=>by simp only [pow_one]; linarith only [(abs_le.mp (h1 x)).1])
    (fun x=>by simp only [pow_one]; linarith only [(abs_le.mp (h1 x)).2])
    (fun t x y=>by
      change (∑ z,(B^t) x z*(B^(1:ℕ)) z y)=(B^(t+1)) x y
      rw [pow_one,pow_succ,Matrix.mul_apply])
  intro t ht x
  have hTR : (t:ℝ)*δ≤(R:ℝ)*δ := mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hδ
  have hTR' : (t:ℝ)*δ≤1/2 := hTR.trans hR
  have hSmallUp : 1/(1-(t:ℝ)*δ)≤1+2*(t:ℝ)*δ := by
    apply (div_le_iff₀ (by linarith : 0<1-(t:ℝ)*δ)).mpr
    nlinarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) hδ)
      (sub_nonneg.mpr hTR')]
  have hL := (off_fresh_finite_row_lower_pow δ hδ hδ1 t).trans (hPow t x).1
  have hU := (hPow t x).2.trans
    ((off_fresh_finite_row_upper_pow δ hδ t hTR').trans hSmallUp)
  have hRP : 0≤(R:ℝ)*δ := by positivity
  exact abs_le.mpr ⟨by linarith only [hL,hTR,hRP],by linarith only [hU,hTR]⟩

#print axioms off_fresh_finite_link_row_volume
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
