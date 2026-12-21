module

public import Response.ER.Tails
@[expose] public section
open Real Finset
noncomputable section
namespace Response.ER.Delay

theorem lower_base {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (j : ℕ) :
    exp (j*(s/2)) ≤ (1+s)^j := by
  have hl : s/2 ≤ log (1+s) := by
    apply le_trans _ (one_sub_inv_le_log_of_pos (by positivity))
    rw [le_sub_comm,inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith
  rw [exp_natCast_mul]
  exact pow_le_pow_left₀ (exp_pos _).le
    ((exp_le_exp.mpr hl).trans_eq (exp_log (by positivity))) _

theorem upper_base (m : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (1+s)^m ≤ exp (m*s) := by
  rw [exp_natCast_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp s]) _

theorem amplify (B ε : ℝ) (hb : 0 < B) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (V C : Type) [Fintype V] [DecidableEq V] [Nontrivial V]
      {m r j : ℕ}, (m:ℝ) ≤ B * Fintype.card V →
      (r:ℝ) ≤ ε * Fintype.card V / 4 → ε * Fintype.card V ≤ (j:ℝ) →
      exp (-(δ*Fintype.card V)) ≤ H (raw V) (win C r) m ∅ →
      H (draw V) (lost C j) m ∅ ≤ exp (B-δ*Fintype.card V) := by
  let s := min 1 (ε/(8*B))
  have hs : 0 < s := by unfold s; positivity
  have hs' : s ≤ 1 := min_le_left _ _
  have hs8 : s*(8*B) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let δ := ε*s/16
  refine ⟨δ,by unfold δ; positivity,?_⟩
  intro V C _ _ _ m r j hm hr hj hq
  let n := (Fintype.card V:ℝ)
  have hn : 0 < n := by unfold n; positivity
  have h0 : 0 ≤ H (draw V) (lost C j) m ∅ :=
    H_nonneg _ _ (fun G => (lost_bit C j G).1) m ∅
  have h1 : (m:ℝ) * n⁻¹ ≤ B := by rw [← div_eq_mul_inv]; exact (div_le_iff₀ hn).mpr hm
  have h2 : (m:ℝ)*s^2 ≤ ε*s*n/8 := by
    have hz := mul_le_mul_of_nonneg_right hs8 (mul_nonneg hs.le hn.le)
    have hm' : (m:ℝ) ≤ B*n := hm
    linarith only [hz,mul_le_mul_of_nonneg_right hm' (sq_nonneg s)]
  apply le_of_mul_le_mul_right _ (exp_pos (-(δ*n)))
  apply le_of_mul_le_mul_left _ (exp_pos (j*(s/2)))
  rw [← mul_assoc]
  apply (mul_le_mul (mul_le_mul_of_nonneg_right (lower_base hs hs' j) h0) hq
    (exp_pos _).le (mul_nonneg (by positivity) h0)).trans
  apply (two_tails C hs.le hs' r j m).trans
  apply (mul_le_mul (mul_le_mul (upper_base r hs.le) (upper_base m (inv_nonneg.mpr hn.le))
    (by positivity) (exp_pos _).le) (upper_base m (sq_nonneg s)) (by positivity)
    (by positivity)).trans
  simp only [← exp_add,exp_le_exp]
  change (r:ℝ)*s + (m:ℝ)*n⁻¹ + (m:ℝ)*s^2 ≤ (j:ℝ)*(s/2) + (B-δ*n-δ*n)
  unfold δ
  change (r:ℝ) ≤ ε*n/4 at hr
  change ε*n ≤ (j:ℝ) at hj
  linarith only [h1,h2,mul_le_mul_of_nonneg_right hr hs.le,mul_le_mul_of_nonneg_right hj hs.le]
end Response.ER.Delay
