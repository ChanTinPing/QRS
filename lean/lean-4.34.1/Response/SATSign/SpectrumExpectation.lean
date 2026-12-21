module

public import Response.SATSign.MellinSeries
public import Response.SATSign.ActualOrbit
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section

namespace Response.SATSign
open MeasureTheory Complex Response.ER
open Response.SATModel (invMoment)

theorem beta_lattice_bounded {j n : ℕ} (hj : j≤512) (hn : n≤32) :
    ∃ M : ℝ, ∀ h : ℕ, ‖betaCoeff (spectralZ n ((j:ℝ)/8)) h‖≤M := by
  let q := (stripSquare j n 2200 1 (ceilDiv (((j*j+16*n*n:ℕ):ℤ)*meshScale) 64):ℝ)/(meshScale:ℝ)
  have hq : 0≤q := (sq_nonneg _).trans (stripSquare_global hj hn 1 le_rfl)
  refine ⟨max 1 (Real.sqrt q),fun h => ?_⟩
  cases h with
  | zero => simpa [betaCoeff] using le_max_left (1:ℝ) (Real.sqrt q)
  | succ h =>
    have hh := stripSquare_global hj hn (h+1) (by omega)
    refine le_max_of_le_right ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_)
    rw [Real.sq_sqrt hq]
    exact hh

noncomputable def pairPower (k : ℕ) (p : UnitInterval × UnitInterval) : ℝ :=
  (p.1.val*p.2.val)^k

theorem pairPower_integral (ρ : Law) (k : ℕ) :
    (∫ p, pairPower k p ∂(Response.SAT.independent ρ ρ)) = (lawMoment ρ k)^2 := by
  unfold pairPower Response.SAT.independent lawMoment
  rw [pow_two]
  simp only [mul_pow]
  exact integral_prod_mul (μ:=ρ.toMeasure) (ν:=ρ.toMeasure) (fun p => p.val^k) (fun p => p.val^k)

theorem pairPower_nonneg (k : ℕ) (p : UnitInterval × UnitInterval) :
    0≤pairPower k p := pow_nonneg (mul_nonneg p.1.property.1 p.2.property.1) _

theorem pairPower_continuous (k : ℕ) : Continuous (pairPower k) := by
  unfold pairPower
  fun_prop

/-- Exchange the binomial series and the real prior law.  Summability is
paid by the actual inverse-moment budget, not a generic analytic or
numerical assumption about the trial table. -/
theorem spectrum_expectation_series {z : ℂ} {M cap : ℝ} {ρ : Law}
    (hr : Response.SAT.Regular ρ ∧ invMoment ρ ≤ cap)
    (hM : ∀ k, ‖betaCoeff z k‖≤M) :
    (∫ p, (logCharacter z (Response.SAT.stay p)).re ∂(Response.SAT.independent ρ ρ)) =
      ∑' k, (betaCoeff z k).re*(lawMoment ρ k)^2 := by
  let ν := Response.SAT.independent ρ ρ
  let F := fun (k : ℕ) (p : UnitInterval × UnitInterval) => (betaCoeff z k).re * pairPower k p
  have hs : Summable (fun k => (lawMoment ρ k)^2) := by
    apply (summable_nat_add_iff 1).mp
    change Summable (fun k => (Response.SATModel.moment ρ (k+1))^2)
    simpa only [zero_add] using (true_squared_tail hr 0).1
  have hInt (k : ℕ) : Integrable (F k) ν := Response.SAT.compact_int
    ((pairPower_continuous k).const_mul _)
  have hN (k : ℕ) : (∫ p, ‖F k p‖ ∂ν) = |(betaCoeff z k).re| *(lawMoment ρ k)^2 := by
    simp only [F,Real.norm_eq_abs,abs_mul,abs_of_nonneg (pairPower_nonneg _ _),integral_const_mul,
      ν,pairPower_integral]
  have hNs : Summable (fun k => ∫ p, ‖F k p‖ ∂ν) := by
    simp_rw [hN]
    exact Summable.of_nonneg_of_le (fun k => mul_nonneg (abs_nonneg _) (sq_nonneg _))
      (fun k => mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans (hM k)) (sq_nonneg _))
      (hs.mul_left M)
  have hAE : ∀ᵐ p : UnitInterval × UnitInterval ∂ν, p.1.val<1 :=
    Measure.quasiMeasurePreserving_fst.ae hr.1.1
  have hId : ∀ᵐ p ∂ν, (logCharacter z (Response.SAT.stay p)).re = ∑' k, F k p := by
    filter_upwards [hAE] with p hp
    let q := p.1.val*p.2.val
    have hq : 0≤q := mul_nonneg p.1.property.1 p.2.property.1
    have hq' : q<1 := (mul_le_of_le_one_right p.1.property.1 p.2.property.2).trans_lt hp
    have hQ : ‖(q:ℂ)‖<1 := by simpa [Complex.norm_real,abs_of_nonneg hq] using hq'
    have heq : logCharacter z (Response.SAT.stay p) = binSeries z (q:ℂ) := by
      rw [binSeries_eq_character hM hQ,logCharacter]
      change cexp ((Real.log (1-q):ℂ)*z) = cexp (Complex.log (1-(q:ℂ))*z)
      rw [Complex.ofReal_log (sub_nonneg.mpr hq'.le)]
      push_cast
      rfl
    rw [heq,binSeries,← Complex.reCLM_apply,Complex.reCLM.map_tsum (binSeries_summable hM hQ)]
    congr 1
    funext k
    unfold F pairPower q
    rw [Complex.reCLM_apply,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero]
  rw [integral_congr_ae hId,← integral_tsum_of_summable_integral_norm hInt hNs]
  apply tsum_congr
  intro k
  change (∫ p, (betaCoeff z k).re*pairPower k p ∂(Response.SAT.independent ρ ρ)) = _
  rw [integral_const_mul,pairPower_integral]

theorem spectrum_exponent_series (rate : ℝ) {ρ : Law} (hρ : Response.SAT.Regular ρ)
    {cap : ℝ} (hc : invMoment ρ ≤ cap) {j n : ℕ} (hj : j≤512) (hn : n≤32) :
    spectralExponent rate ρ n ((j:ℝ)/8) =
      2*rate*∑' k : ℕ, (betaCoeff (spectralZ n ((j:ℝ)/8)) (k+1)).re*(lawMoment ρ (k+1))^2 := by
  obtain ⟨M,hM⟩ := beta_lattice_bounded hj hn
  have h0 : lawMoment ρ 0=1 := by simp [lawMoment]
  have hm : Summable fun k => (lawMoment ρ k)^2 := by
    apply (summable_nat_add_iff 1).mp
    change Summable (fun k => (Response.SATModel.moment ρ (k+1))^2)
    simpa only [zero_add] using (true_squared_tail ⟨hρ,hc⟩ 0).1
  have hs : Summable fun k => (betaCoeff (spectralZ n ((j:ℝ)/8)) k).re*(lawMoment ρ k)^2 := by
    apply Summable.of_norm_bounded (hm.mul_left M)
    intro k
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (lawMoment ρ k))]
    exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans (hM k)) (sq_nonneg _)
  unfold spectralExponent
  rw [spectrum_expectation_series ⟨hρ,hc⟩ hM,← hs.sum_add_tsum_nat_add 1,Finset.sum_range_one,h0,betaCoeff]
  simp [add_sub_cancel_left]

/-- The exponent remainder for the true fixed-point update. The factor
1/2 survives the square-tail argument and is paid only once. -/
theorem spectrum_exponent_tail {rate : ℝ} (hr : 0≤rate) {ρ : Law} {cap : ℝ}
    (hρ : Response.SAT.Regular ρ ∧ invMoment ρ ≤ cap)
    {j n : ℕ} (hj : j≤512) (hn : n≤32) (H : ℕ)
    (hCut : j^2+16*n^2 ≤ 64*((n+2)*(H+1)+1)) :
    let z := spectralZ n ((j:ℝ)/8)
    |spectralExponent rate ρ n ((j:ℝ)/8) -
      2*rate*∑ k ∈ Finset.range H, (betaCoeff z (k+1)).re*(lawMoment ρ (k+1))^2| ≤
      (2*rate) * ‖betaCoeff z (H+1)‖ *
      ((lawMoment ρ H)/2*(cap-1-∑ k ∈ Finset.range H,lawMoment ρ (k+1))) := by
  let z := spectralZ n ((j:ℝ)/8)
  let f := fun k : ℕ => (betaCoeff z (k+1)).re * (lawMoment ρ (k+1))^2
  obtain ⟨M,hM⟩ := beta_lattice_bounded hj hn
  have hsq : Summable (fun k => (lawMoment ρ (k+1))^2) := by
    change Summable (fun k => (Response.SATModel.moment ρ (k+1))^2)
    simpa only [zero_add] using (true_squared_tail hρ 0).1
  have hs : Summable f := by
    refine Summable.of_norm_bounded (hsq.mul_left M) fun k => ?_
    simp only [f]
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (lawMoment ρ (k+1)))]
    exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans (hM (k+1))) (sq_nonneg _)
  have hc := true_squared_tail hρ H
  change Summable (fun k => (lawMoment ρ (H+k+1))^2) ∧
    _ ≤ (lawMoment ρ H)/2*(cap-1-∑ k ∈ Finset.range H,lawMoment ρ (k+1)) at hc
  let T := ‖betaCoeff z (H+1)‖
  have ht (k : ℕ) : |f (k+H)|≤T*(lawMoment ρ (H+k+1))^2 := by
    unfold f
    rw [abs_mul,abs_of_nonneg (sq_nonneg (lawMoment ρ (k+H+1))),Nat.add_comm k H]
    refine mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans ?_) (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (betaCoeff_tail_nonincreasing n (H+1) j hCut _ (by omega))
  have hS : |∑' k,f (k+H)| ≤ T*∑' k, (lawMoment ρ (H+k+1))^2 := by
    have hU (k : ℕ) : ‖f (k+H)‖≤T*(lawMoment ρ (H+k+1))^2 := by
      simpa only [Real.norm_eq_abs] using ht k
    have hF : Summable (fun k => ‖f (k+H)‖) :=
      .of_nonneg_of_le (fun _ => norm_nonneg _) hU (hc.1.mul_left T)
    rw [← Real.norm_eq_abs,← tsum_mul_left]
    exact (norm_tsum_le_tsum_norm hF).trans (hF.tsum_le_tsum hU (hc.1.mul_left T))
  change |spectralExponent rate ρ n ((j:ℝ)/8) - 2*rate*∑ k ∈ Finset.range H,f k| ≤ _
  rw [spectrum_exponent_series rate hρ.1 hρ.2 hj hn]
  change |2*rate*(∑' k,f k)-2*rate*∑ k ∈ Finset.range H,f k| ≤ _
  rw [← hs.sum_add_tsum_nat_add H,mul_add,add_sub_cancel_left,abs_mul,abs_of_nonneg (by positivity : 0≤2*rate),
    mul_assoc]
  have h := mul_le_mul_of_nonneg_left (hS.trans (mul_le_mul_of_nonneg_left hc.2 (norm_nonneg _))) (show 0≤2*rate by positivity)
  dsimp only [T,z] at h
  linarith only [h]

end Response.SATSign
