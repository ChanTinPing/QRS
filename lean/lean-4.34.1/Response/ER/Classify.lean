module

public import Response.ER.LowRange
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.ER

theorem bootstrap_mean {x d s : ℝ} (hx : 4 ≤ x) (hl : 128 ≤ log x)
    (lo : (2*x-1)*log x-2 ≤ d) (hi : d ≤ (2*x-1)*log x)
    (hs : s ≤ 1/4) (h0 : 0 ≤ s) (hp : s ≤ (x-1)*exp (-d*(1-s)/x)) :
    s ≤ 2/(x-1) := by
  have hx' : 0 < x := by linarith
  have hm : 0 < x-1 := by linarith
  have hq := exp_quarter hl
  have hbig : 16*log x ≤ x :=
    hq.trans ((exp_le_exp.mpr (show log x/4 ≤ log x by linarith)).trans_eq (exp_log hx'))
  have hd : (2*log x - 1/4)*x ≤ d := by linarith
  have hd' : d ≤ 2*log x*x := by linarith
  have he : s ≤ exp (-(log x/4)) := by
    refine hp.trans ((mul_le_mul_of_nonneg_right (sub_le_self x zero_le_one)
      (exp_pos _).le).trans ?_)
    calc
      _ = exp (log x + -d*(1-s)/x) := by rw [exp_add,exp_log hx']
      _ ≤ _ := by
        apply exp_le_exp.mpr
        rw [← le_sub_iff_add_le',div_le_iff₀ hx']
        nlinarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ d by nlinarith),hd,
          mul_le_mul_of_nonneg_right hl hx'.le,hx]
  have hv : 16*log x*s ≤ 1 := by
    refine (mul_le_mul hq he h0 (exp_pos _).le).trans ?_
    rw [← exp_add,add_neg_cancel,exp_zero]
  have ht : -d*(1-s)/x ≤ log 2 - (log x+log x) := by
    have e := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
    rw [log_inv] at e
    rw [div_le_iff₀ hx']
    nlinarith only [hd, mul_le_mul_of_nonneg_right hd' h0, mul_le_mul_of_nonneg_right hv hx'.le,
      mul_le_mul_of_nonneg_right e hx'.le,hx]
  have he₂ : exp (-d*(1-s)/x) ≤ 2/x^2 := by
    refine (exp_le_exp.mpr ht).trans (le_of_eq ?_)
    rw [exp_sub,exp_add,exp_log hx',exp_log (by norm_num : (0:ℝ)<2),sq]
  apply hp.trans
  apply (mul_le_mul_of_nonneg_left he₂ hm.le).trans
  field_simp
  linarith

theorem negative_fixed_small {k : ℕ} {d : ℝ} (hk : 4 ≤ k) (hl : 128 ≤ log k)
    (lo : (2*(k:ℝ)-1)*log k-2 ≤ d) (hi : d ≤ (2*(k:ℝ)-1)*log k)
    (hd : 0 ≤ d) (P : Law) (hP : P = transform (by omega : 2 ≤ k) hd P)
    (hneg : phi k d P < 0) : wild P ≤ 2/((k:ℝ)-1) := by
  have hk' : 2 ≤ k := by omega
  have h1 : 1/4 < 1-wild P := lt_of_not_ge fun h =>
    hneg.not_ge (low_nonnegative hk hl lo hi P h)
  have h2 : 3/4 < 1-wild P := lt_of_not_ge fun h =>
    hneg.not_ge (middle_positive hk' (by linarith) hd lo hi P h1.le h).le
  apply bootstrap_mean (s := wild P) (by exact_mod_cast hk) hl lo hi (by linarith)
    (integral_nonneg fun u => u.property.1)
  exact (congrArg wild hP).le.trans (mean_upper hk' hd P)

/-- Only one small-mean law needs to be tested, with all measures allowed
in the original optimization. -/
theorem reduce_all_laws {k : ℕ} {d : ℝ} (hk : 10000 ≤ k) (hl : 128 ≤ log k)
    (lo : (2*(k:ℝ)-1)*log k-2 ≤ d) (hi : d ≤ (2*(k:ℝ)-1)*log k) :
    ∃ hd : 0 < d, ∃ P : Law,
      (∀ Q : Law, (wild Q ≤ 2/((k:ℝ)-1) ∧ Q = transform (by omega : 2 ≤ k) hd.le Q) ↔ Q = P) ∧
      ((∃ Q : Law, phi k d Q < 0) ↔ phi k d P < 0) := by
  obtain ⟨hd,P,hp,huniq⟩ := small_branch hk lo hi
  refine ⟨hd,P,fun Q => ⟨fun h => huniq Q h,fun h => h.symm ▸ hp⟩,?_,fun h => ⟨P,h⟩⟩
  rintro ⟨Q,hQ⟩
  obtain ⟨R,hR,hm⟩ := optimal_fixed_point_exists (by omega : 2 ≤ k) hd
  have hn := (hm Q).trans_lt hQ
  have hs := negative_fixed_small (by omega : 4 ≤ k) hl lo hi hd.le R hR hn
  rwa [← huniq R ⟨hs,hR⟩]
end Response.ER
