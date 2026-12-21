module

public import CriticalQueryActualLatePhysicalPerronLabels
@[expose] public section

/-! Quantitative dependence of the signed old-column shape debt on
the true degree energy. The population degree energy is an explicit
input; neither a tiny pointwise tolerance nor an ER surrogate replaces it. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

set_option linter.unnecessarySeqFocus false in
theorem native_late_perron_coeff_debt_from_degree_energy
    (G : SimpleGraph V) [DecidableRel G.Adj] (Λ L Δ B : ℝ) (φ : V→ℝ)
    (hEq : ∀ x,hostStep G 1 φ x=Λ*φ x)
    (hNorm : ∑ x,(φ x)^2=(Fintype.card V:ℝ))
    (hD : 0<forestActualMeanDegree univ G)
    (hΛ : forestActualMeanDegree univ G≤Λ)
    (hNext : Λ≤2*forestActualMeanDegree univ G)
    (hL : 0≤L) (hL2 : L≤forestActualMeanDegree univ G/2)
    (hSpec : forestSpectralOpOK univ G (L^2))
    (hΔ0 : 0≤Δ) (hΔ : ∀ x,degreeReal G x≤Δ) (hΔD : Δ≤2*forestActualMeanDegree univ G)
    (hB : (forestActualMeanDegree univ G)^2/(Fintype.card V:ℝ)≤B)
    (hRate : let D := forestActualMeanDegree (univ : Finset V) G
      let E := euclid (fun x=>degreeReal G x-D)
      euclid (fun x=>φ x-1)≤2*E/(Λ-L) ∧ Λ-D≤E^2/((Fintype.card V:ℝ)*(Λ-L))) :
    let D := forestActualMeanDegree (univ : Finset V) G
    let U := (euclid (fun x=>degreeReal G x-D))^2
    (∑ y,(coeff (fun x=>codegreeOff G x y) φ-D^2/(Fintype.card V:ℝ))^2)≤
      876*B^2*(U/D^2)+12*B := by
  dsimp only
  let D := forestActualMeanDegree (univ : Finset V) G
  let N := (Fintype.card V:ℝ)
  let E := euclid (fun x=>degreeReal G x-D)
  let U := E^2
  have hN : 0<N := by
    change (0:ℝ)<(Fintype.card V:ℝ)
    exact_mod_cast (show 0<Fintype.card V from Fintype.card_pos)
  have hU : 0≤U := sq_nonneg _
  have hE0 : 0≤E := Real.sqrt_nonneg _
  change 0<D at hD
  change D^2/N≤B at hB
  have hB0 : 0≤B := (div_nonneg (sq_nonneg _) hN.le).trans hB
  have hH : D/2≤Λ-L := by linarith
  have hL0 : 0<Λ-L := (half_pos hD).trans_le hH
  have hΛ0 : 0<Λ := hD.trans_le hΛ
  have hRate1 : euclid (fun x=>φ x-1)≤4*E/D := by
    apply hRate.1.trans
    have hh := div_le_div_of_nonneg_left (show 0≤2*E by positivity) (half_pos hD) hH
    convert hh using 1 <;> ring
  have hRate2 : Λ-D≤2*U/(N*D) := by
    apply hRate.2.trans
    have hh := div_le_div_of_nonneg_left hU (mul_pos hN (half_pos hD))
      (mul_le_mul_of_nonneg_left hH hN.le)
    convert hh using 1 <;> field_simp [hN.ne',hD.ne'] <;> ring
  have hEnergy : U≤N*D^2 := by
    have h := native_host_error_operator_norm G hL hSpec (fun _=>1)
    rw [host_euclid_ones,funext (host_error_operator_constant_profile G)] at h
    have hh : E≤D*√N := h.trans (mul_le_mul_of_nonneg_right (show L≤D by linarith) (Real.sqrt_nonneg _))
    have hSq := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mpr hh
    rw [mul_pow,Real.sq_sqrt hN.le,mul_comm] at hSq
    exact hSq
  have hPhi : (∑ x,(φ x-1)^2)≤16*(U/D^2) := by
    have hh := (sq_le_sq₀ (Real.sqrt_nonneg _) (show 0≤4*E/D by positivity)).mpr hRate1
    change (euclid (fun x=>φ x-1))^2≤(4*E/D)^2 at hh
    unfold euclid at hh
    rw [Real.sq_sqrt (by positivity)] at hh
    change (∑ x,(φ x-1)^2)≤(4*E/D)^2 at hh
    exact hh.trans_eq (by unfold U; field_simp [hN.ne',hD.ne']; ring)
  have h1 : (Λ^2/N)^2*(∑ x,(φ x-1)^2)≤256*B^2*(U/D^2) := by
    have hh : Λ^2/N≤4*B := by
      have h := (sq_le_sq₀ hΛ0.le (by positivity)).mpr hNext
      have h' := div_le_div_of_nonneg_right h hN.le
      have h'' := mul_le_mul_of_nonneg_left hB (show 0≤(4:ℝ) by norm_num)
      change Λ^2/N≤(2*D)^2/N at h'
      exact h'.trans (by convert h'' using 1; ring)
    have ht := (sq_le_sq₀ (by positivity) (by positivity)).mpr hh
    have hv := mul_le_mul ht hPhi (by positivity) (by positivity)
    convert hv using 1 <;> ring
  have h2 : N*((Λ^2-D^2)/N)^2≤36*B^2*(U/D^2) := by
    have hS : 0≤Λ-D := sub_nonneg.mpr hΛ
    have hUpper : Λ^2-D^2≤6*U/N := by
      have h := mul_le_mul hRate2 (show Λ+D≤3*D by linarith) (by linarith)
        (by positivity : 0≤2*U/(N*D))
      have ht : (2*U/(N*D))*(3*D)=6*U/N := by field_simp [hN.ne',hD.ne']; ring
      rw [ht] at h
      nlinarith only [h]
    have hSQ : ((Λ^2-D^2)/N)^2≤(6*U/N^2)^2 := by
      apply (sq_le_sq₀ (div_nonneg (by nlinarith [mul_nonneg hS (add_nonneg hΛ0.le hD.le)]) hN.le)
        (by positivity)).mpr
      exact (div_le_div_of_nonneg_right hUpper hN.le).trans_eq (by rw [div_div,pow_two])
    have hu : U/N^2≤B := by
      have hh := div_le_div_of_nonneg_right hEnergy (sq_nonneg N)
      have he : N*D^2/N^2=D^2/N  := by field_simp [hN.ne']; ring
      rw [he] at hh
      exact hh.trans hB
    have hd : U/N^3≤B/N := by
      have hh := div_le_div_of_nonneg_right hu hN.le
      rw [div_div,←pow_succ] at hh
      exact hh
    calc
      _≤N*(6*U/N^2)^2 := mul_le_mul_of_nonneg_left hSQ hN.le
      _=36*(U/N^3)*U := by field_simp [hN.ne',hD.ne']; ring
      _≤36*(B/N)*U := by gcongr
      _≤36*(B*(B/D^2))*U := by
        have hDD : 1/N≤B/D^2 := by
          apply (le_div_iff₀ (sq_pos_of_pos hD)).mpr
          convert hB using 1; ring
        have hG := mul_le_mul_of_nonneg_left hDD hB0
        rw [mul_one_div] at hG
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG (by norm_num)) hU
      _=_ := by ring
  have h3 : N*(Δ/N)^2≤4*B := by
    have hd := (sq_le_sq₀ hΔ0 (show 0≤2*D by positivity)).mpr hΔD
    calc
      _=Δ^2/N := by field_simp [hN.ne',hD.ne']; ring
      _≤(2*D)^2/N := div_le_div_of_nonneg_right hd hN.le
      _=4*(D^2/N) := by ring
      _≤_ := mul_le_mul_of_nonneg_left hB (by norm_num)
  have h := actual_late_perron_coeff_squared_error G φ Λ D Δ hEq hNorm hΔ
  change (∑ y,(coeff (fun x=>codegreeOff G x y) φ-D^2/N)^2)≤_
  exact h.trans (by linarith only [h1,h2,h3])

#print axioms native_late_perron_coeff_debt_from_degree_energy
end
end JSP960.CriticalQuery.FixedSample
