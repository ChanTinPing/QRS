module

public import Response.Overlap.Across
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Response.Overlap
variable {I : Type} [Fintype I]
variable {x : I → I → ℝ} (h : Bistochastic x)
include h in
theorem charge (r : I → ℝ) (A C : Finset I) (hc : C.card = A.card) (k a u v : ℝ)
    (hl : ∀ i ∈ A, k * r i ≤ u - a * mass (x i) Cᶜ)
    (hs : ∀ i ∈ Aᶜ, k * r i ≤ v + a * mass (x i) C) :
    k * ∑ i, r i ≤ A.card * u + (Aᶜ).card * v := by
  rw [← sum_add_sum_compl A, mul_add,mul_sum,mul_sum]
  apply (add_le_add (sum_le_sum hl) (sum_le_sum hs)).trans
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,across h A C hc,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  linarith

theorem large_gap {k a b : ℝ} (hk : 1000 ≤ k) (he : k = a + b)
    (ha : 1 ≤ a) (hb : 100 ≤ b) :
    a * 16 + b * (-(0.44:ℝ) * a) ≤ -(0.4:ℝ) * k := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem small_gap {k a b : ℝ} (hk : 1000 ≤ k) (he : k = a + b)
    (hb : 1 ≤ b) :
    a * 0.6 + b * (-1.8 * k) ≤ -(0.4:ℝ) * k := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ k by linarith)]

structure Flat (k : ℝ) (x : I → ℝ) (r : ℝ) : Prop where
  tiny : ∀ j, x j ≤ 0.001
  nonpos : r ≤ 0
  deficit : ∀ C : Finset I, k * r ≤ -0.44 * C.card + 0.88 * k * mass x C

structure Peak (k : ℝ) (x : I → ℝ) (r : ℝ) (j : I) : Prop where
  big : 1/2 < x j
  wide : ∀ T : Finset I, j ∉ T → k * r ≤ 16 - 0.88 * k * mass x T
  narrow : ∀ T : Finset I, j ∉ T → T.card ≤ 100 → k * r ≤ 0.6 - 2 * k * mass x T

theorem Flat.tight {k : ℝ} {x : I → ℝ} {r : ℝ} (p : Flat k x r) (hk : 0 ≤ k)
    (hx : ∑ j, x j = 1) (C : Finset I) (hc : (Cᶜ).card ≤ 100) :
    k * r ≤ -1.8 * k + 2 * k * mass x C := by
  have h1 := sum_le_sum (s := Cᶜ) fun j _ => p.tiny j
  rw [sum_const,nsmul_eq_mul] at h1
  have h2 : ((Cᶜ).card:ℝ) ≤ 100 := by exact_mod_cast hc
  have h3 : mass x Cᶜ ≤ 0.1 := by unfold mass; linarith
  rw [mass_compl hx] at h3
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hk p.nonpos]
end Response.Overlap
