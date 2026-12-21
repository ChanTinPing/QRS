module

public import Response.SATSign.FaceHighRho
public import Response.SATSign.FaceHighTaylor
public import Response.SATSign.FaceHighAffine
@[expose] public section

namespace Response.SATSign
open MeasureTheory Set Finset
open Response.ER (UnitInterval Law)
open Response.SAT

noncomputable def warningUpperRate (dU μU l : ℝ) (j : ℕ) : ℝ :=
    dU*min (μU^2-l^2) (μU^2*((1-1/((j:ℝ)+1))^j/((j:ℝ)+1)))

theorem warningUpperRate_bound {d dU μU l M : ℝ} {prior : Law} {Γ : ChannelLaw}
    (hd : 0≤d) (hdU : d≤dU) (hCal : Calibrated prior Γ)
    (hμ : lawMoment prior 1≤μU) (hl : 0≤l) (hM : mixed Γ 2 0=M) (hMl : l≤M) (j : ℕ) :
    highBlueR d Γ (j+1) 0≤warningUpperRate dU μU l j := by
  have hm0 : 0≤lawMoment prior 1 := integral_nonneg fun u=>pow_nonneg u.property.1 _
  have hsq : lawMoment prior 1^2≤μU^2 := pow_le_pow_left₀ hm0 hμ 2
  have ha := highBlue_rho_mono hd Γ (j:=j+1) (by omega)
  rw [highBlueR_mixed d Γ 1 0,highBlue_calibratedMean hCal,hM] at ha
  have h₁ := (sub_le_sub hsq (pow_le_pow_left₀ hl hMl 2))
  have hD : 0≤dU := hd.trans hdU
  have hs : 0≤lawMoment prior 1^2-M^2 := by
    have := highBlueMomentGap_nonneg Γ 1 0
    rwa [highBlueMomentGap,highBlue_calibratedMean hCal,hM] at this
  have H₁ := ha.trans (mul_le_mul hdU h₁ hs hD)
  have hG : 0≤(1-1/((j:ℝ)+1))^j/((j:ℝ)+1) := by
    have hD' : (1:ℝ)≤(j:ℝ)+1 := by linarith only [Nat.cast_nonneg (α:=ℝ) j]
    exact div_nonneg (pow_nonneg (sub_nonneg.2 ((div_le_one (by positivity)).2 hD')) _) (by positivity)
  have hb := highBlue_rho_peak hd Γ j
  rw [highBlue_calibratedMean hCal] at hb
  have H₂ : highBlueR d Γ (j+1) 0≤dU*(μU^2*((1-1/((j:ℝ)+1))^j/((j:ℝ)+1))) := hb.trans (by
    rw [mul_assoc]
    exact mul_le_mul hdU (mul_le_mul_of_nonneg_right hsq hG) (mul_nonneg (sq_nonneg _) hG) hD)
  rw [warningUpperRate,mul_min_of_nonneg _ _ hD]
  exact le_min H₁ H₂

theorem warningLowerFirstHit {d dL μL h M : ℝ} {prior : Law} {Γ : ChannelLaw}
    (hdL : 0≤dL) (hD : dL≤d) (hCal : Calibrated prior Γ)
    (hμL : 0≤μL) (hμ : μL≤lawMoment prior 1) (hM : mixed Γ 2 0=M)
    (hM0 : 0≤M) (hMh : M≤h) (hx : 0≤μL^2-h^2) :
    1-Real.exp (-(dL*(μL^2-h^2)))≤highBluePoissonHit d Γ 1 := by
  apply highBlue_pLower
  rw [highBlueR_mixed d Γ 1 0,highBlue_calibratedMean hCal,hM]
  exact mul_le_mul hD (sub_le_sub (pow_le_pow_left₀ hμL hμ 2) (pow_le_pow_left₀ hM0 hMh 2)) hx (hdL.trans hD)

/-- Moment boxes supply a signed lower shift and its exact loss aperture;
no assumed sign on a rounded row is needed. -/
theorem warningShift_box (P : Law) (T j : ℕ) (w : ℕ→ℕ→ℝ) (lo hi : ℕ→ℝ)
    (hLo : ∀ k,0≤lo k) (hBound : ∀ k,lo k≤lawMoment P k ∧ lawMoment P k≤hi k)
    (hw : ∀ t,0≤w j t) :
    let B := ∑ t∈range (T+1),w j t*((lo (j+t))^2-(hi (j+1+t))^2)
    let e := ∑ t∈range (T+1),w j t*
      ((hi (j+t))^2-(lo (j+t))^2+((hi (j+1+t))^2-(lo (j+1+t))^2))
    0≤e ∧ warningShift P T w j-e≤B ∧ B≤warningShift P T w j := by
  have hSq (k : ℕ) : (lo k)^2≤(lawMoment P k)^2 ∧ (lawMoment P k)^2≤(hi k)^2 :=
    ⟨pow_le_pow_left₀ (hLo k) (hBound k).1 2,
      pow_le_pow_left₀ ((hLo k).trans (hBound k).1) (hBound k).2 2⟩
  dsimp only
  refine ⟨sum_nonneg (fun t _=>mul_nonneg (hw t) ?_),?_,?_⟩
  · linarith only [(hSq (j+t)).1,(hSq (j+t)).2,(hSq (j+1+t)).1,(hSq (j+1+t)).2]
  · unfold warningShift
    rw [← sum_sub_distrib]
    refine sum_le_sum fun t _=>?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith only [(hSq (j+t)).2,(hSq (j+1+t)).1]) (hw t)
  · unfold warningShift
    refine sum_le_sum fun t _=>?_
    exact mul_le_mul_of_nonneg_left (sub_le_sub (hSq (j+t)).1 (hSq (j+1+t)).2) (hw t)

end Response.SATSign
