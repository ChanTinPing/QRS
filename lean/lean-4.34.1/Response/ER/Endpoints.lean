module

public import Response.ER.Scalar
public import Response.ER.Integrated
@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Response.ER
variable {k : ℕ}

theorem small_error {x d s : ℝ} (hx : 10000 ≤ x) (hl : 128 ≤ log x)
    (hd : d = (2*x-1)*log x-2) (hs : s ≤ 2/(x-1)) :
    let a := x * exp (-d*(1-s)/x)
    a/2+a^2/2 ≤ 4/(5*x) := by
  have h0 : 0 < x := by linarith
  have hm : 0 < x-1 := by linarith
  have h2 : (1:ℝ)/3 ≤ log (3/2) := by
    have e := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (3/2)⁻¹)
    rw [log_inv] at e
    norm_num at e
    linarith
  have hu : 50 * log x ≤ x := by
    have h := log_le_sub_one_of_pos (sqrt_pos.mpr h0)
    rw [log_sqrt h0.le] at h
    have h' : 100 ≤ √x := by nlinarith [sq_sqrt h0.le, sqrt_nonneg x]
    nlinarith [sq_sqrt h0.le]
  have hd0 : 0 < d := by nlinarith
  have hb : d*s ≤ 8*log x := by
    apply (mul_le_mul_of_nonneg_left hs hd0.le).trans
    rw [← mul_div_assoc,div_le_iff₀ hm]
    nlinarith
  have he : exp (-d*(1-s)/x) ≤ (3/2)/x^2 := by
    have u : -d*(1-s)/x ≤ log (3/2) - (log x + log x) := by
      rw [div_le_iff₀ h0]
      nlinarith only [hx,hb,hd,hu,mul_le_mul_of_nonneg_right h2 h0.le]
    refine (exp_le_exp.mpr u).trans (le_of_eq ?_)
    rw [exp_sub,exp_add,exp_log h0,exp_log (by norm_num : (0:ℝ)<3/2),sq]
  dsimp only
  apply le_trans (b := (x*((3/2)/x^2))/2 + (x*((3/2)/x^2))^2/2) (by gcongr)
  field_simp
  linarith

theorem left_positive (hk : 10000 ≤ k) (hl : 128 ≤ log k) : 0 < score k (left k) := by
  obtain ⟨hd,P,hp,_,he,_⟩ := score_attained hk (left_mem_Icc.mpr (endpoints hk).2)
  have h : (10000:ℝ) ≤ k := by exact_mod_cast hk
  have h₁ := (baseline h hl).1
  have h₂ := small_error (d := left k) (s := wild P) h hl rfl hp
  have h₃ := sharp_lower (by omega : 2 ≤ k) hd.le P
  rw [he]
  dsimp only [expectedMissing,left] at h₂ h₃
  unfold left
  linarith only [h₁,h₂,h₃]

theorem right_negative (hk : 10000 ≤ k) (hl : 128 ≤ log k) : score k (right k) < 0 := by
  obtain ⟨hd,_,_,_,_,hm⟩ := score_attained hk (right_mem_Icc.mpr (endpoints hk).2)
  have h : (10000:ℝ) ≤ k := by exact_mod_cast hk
  have hx : 0 < (k:ℝ)-1 := by linarith
  have hk' : 2 ≤ k := by omega
  have hp : hard ∈ tests k := by
    change wild hard ≤ _
    rw [show wild hard = 0 by simp [wild,hard,origin]]
    positivity
  have he : phi k (right k) hard = vertex k (right k) hard +
      right k / 2 * energy k hard hard := by
    unfold phi energy
    rw [integral_neg,mul_neg,← sub_eq_add_neg]
    rfl
  apply lt_of_le_of_lt (hm hard hp)
  rw [he]
  have ht := (vertex_sandwich hk' hd.le hard).2
  rw [hard_energy hk'] at ht ⊢
  unfold right at ht ⊢
  linarith only [(baseline h hl).2,ht]

/-- Identification on the full space of laws, with no sign, uniqueness or
differentiability assumptions on test functions. -/
theorem variational_zero (hk : 10000 ≤ k) (hl : 128 ≤ log k) :
    threshold k ∈ Ioo (left k) (right k) ∧ score k (threshold k) = 0 ∧
      ∀ x ∈ Icc (left k) (right k), score k x = 0 → x = threshold k :=
  locate hk hl (left_positive hk hl) (right_negative hk hl)

end Response.ER
