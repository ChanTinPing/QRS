module

public import Response.ER.Tilt
@[expose] public section
open MeasureTheory Real Finset
noncomputable section
namespace Response.ER
variable {k : ℕ} {d : ℝ}

theorem log_bad (hk : 2 ≤ k) {j : ℕ} (u : Fin j → UnitInterval) :
    -(((1-1/(k:ℝ))⁻¹)^j * (1-Z k (inputs u))) ≤ log (Z k (inputs u)) := by
  have hz := z_pos hk u
  have h₁ := lower hk _ (inputs_mem u)
  rw [show (inputs u).length = j by simp [inputs]] at h₁
  have h₂ := log_le_sub_one_of_pos (inv_pos.mpr hz)
  rw [log_inv] at h₂
  have h₃ := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le
    (pow_pos (base_pos hk) _) h₁) (sub_nonneg.mpr (bounds hk _ (inputs_mem u)).2.2)
  rw [one_div,one_div,inv_mul_eq_div,show (1-Z k (inputs u))/Z k (inputs u) =
    (Z k (inputs u))⁻¹ - 1 by field_simp] at h₃
  rw [inv_pow]
  linarith

theorem vertex_low (hk : 2 ≤ k) (hd : 0 ≤ d) (P : Law) :
    -(exp (d/((k:ℝ)-1)) * (1 - exp (-(d/((k:ℝ)-1))*(1-wild P)))^k) ≤ vertex k d P := by
  let a := (1-1/(k:ℝ))⁻¹
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  have hm : 0 < (k:ℝ)-1 := by linarith
  have ha : a = k/((k:ℝ)-1) := by
    unfold a
    rw [show (1-1/(k:ℝ))=((k:ℝ)-1)/k by field_simp,inv_div]
  have he₁ : d*(a-1) = d/((k:ℝ)-1) := by rw [ha];field_simp;ring
  have he₂ : -d*a*(1-wild P)/k = -(d/((k:ℝ)-1))*(1-wild P) := by rw [ha];field_simp
  have h := (tilt hk P d a).neg
  rw [he₁,he₂] at h
  apply hasSum_le _ h (summable_vertex hk hd P).hasSum
  intro j
  have : IsProbabilityMeasure (listLaw P j) := by unfold listLaw;infer_instance
  have h1 : Continuous (fun u : Fin j → UnitInterval => -(a^j * (1-Z k (inputs u)))) :=
    (continuous_const.mul (continuous_const.sub (continuous_Z hk j))).neg
  have h2 := (continuous_Z hk j).log fun u => (z_pos hk u).ne'
  have h3 := integral_mono
    (μ := listLaw P j)
    (h1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (h2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun u => log_bad hk u)
  rw [integral_neg,integral_const_mul] at h3
  rw [mul_assoc,← mul_neg]
  exact mul_le_mul_of_nonneg_left h3 (mass_nonneg hd _)
end Response.ER
