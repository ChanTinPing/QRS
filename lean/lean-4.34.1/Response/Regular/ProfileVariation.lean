module

public import Response.Regular.MaskMoments
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {k U : ℝ}

theorem profile_variation (hk : 1 ≤ k) (card : (Fintype.card C:ℝ) = k)
    {V : Labels C → ℝ} (nv : ∀ i, 0 ≤ V i)
    (p : ℝ) (T : Labels C → Labels C → ℝ)
    (s : ∀ i, squareProfile (rowShift p T i) (150000*U*(V i)^2) (150000*(V i)^2))
    (a : Labels C) :
    (maskVariation p T a)^2 ≤ 153600000*k^3*(maskSize (reciprocalRoot k) V a)^2 := by
  have kp : 0 < k := by linarith
  let W := maskSize (reciprocalRoot k) V a
  let f := fun i => ∑ b, |rowShift p T (mask a i) b|
  have h : ((Finset.univ : Finset (Labels C)).card:ℝ) ≤ 4*k^2 := by
    simp only [Finset.card_univ,Labels,Fintype.card_prod,Fintype.card_option,Nat.cast_mul,
      Nat.cast_add,Nat.cast_one,card]
    nlinarith
  have m (i) : (f i)^2 ≤ 600000*k^3*W^2 := by
    have g : (V (mask a i))^2 ≤ k*W^2 := by
      have v := (mask_dominates hk nv a).2.2 i
      rw [one_div,inv_mul_le_iff₀ kp] at v
      exact v
    have t := (s (mask a i)).2.2.2.trans
      (mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ) ≤ 150000))
    exact (sum_sq_bound Finset.univ (rowShift p T (mask a i)) h).trans
      ((mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ 4*k^2)).trans_eq (by ring))
  have l := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Bool × Bool => (1:ℝ)) f
  have u := Finset.sum_le_sum (s := Finset.univ) fun i _ => m i
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    show Fintype.card (Bool × Bool) = 4 by decide] at l u
  change (4*∑ i, f i)^2 ≤ 153600000*k^3*W^2
  rw [mul_pow]
  norm_num at l u
  linarith only [l,u]

end Response.Regular
