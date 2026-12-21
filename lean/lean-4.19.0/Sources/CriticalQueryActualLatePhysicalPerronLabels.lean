module

public import CriticalQueryActualLatePhysicalPerronPointwise
public import CriticalQueryActualLatePerronPair
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V]

theorem native_perron_normalized_mean_at_least_half (G : SimpleGraph V) [DecidableRel G.Adj]
    {Λ L : ℝ} {φ : V→ℝ} (hD : 0<forestActualMeanDegree univ G) (hL : 0≤L)
    (hΛ : forestActualMeanDegree univ G≤Λ) (hThin : L≤forestActualMeanDegree univ G/6)
    (hSpec : forestSpectralOpOK univ G (L^2))
    (hErr : euclid (fun x=>φ x-1)≤2*euclid (fun x=>degreeReal G x-forestActualMeanDegree univ G)/(Λ-L)) :
    (1/2:ℝ)≤hostMean φ := by
  let d := forestActualMeanDegree (univ : Finset V) G
  let R := Real.sqrt (Fintype.card V:ℝ)
  have hN : 0<(Fintype.card V:ℝ) := by exact_mod_cast (show 0<Fintype.card V from Fintype.card_pos)
  have hR : 0<R := Real.sqrt_pos.mpr hN
  have hΛL : 0<Λ-L := by linarith
  have hA : euclid (fun x=>degreeReal G x-d)≤L*R := by
    have h := native_host_error_operator_norm G hL hSpec (fun _=>1)
    rw [host_euclid_ones,funext (host_error_operator_constant_profile G)] at h
    exact h
  have hB : euclid (fun x=>φ x-1)≤R/2 := by
    have hh := hErr.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA (by norm_num)) hΛL.le)
    apply hh.trans
    apply (div_le_iff₀ hΛL).mpr
    have H : 2*L≤(Λ-L)/2 := by linarith
    have hm := mul_le_mul_of_nonneg_right H hR.le
    linarith only [hm]
  have hM := native_mean_bound_norm (fun x=>φ x-1)
  have hR' : |hostMean φ-1|≤1/2 := by
    have hM' : hostMean (fun x=>φ x-1)=hostMean φ-1 := by
      change hostMean (fun x=>φ x+(-1:ℝ))=_
      rw [host_mean_add,host_mean_const]
      rfl
    rw [hM'] at hM
    apply hM.trans
    exact (div_le_iff₀ hR).mpr (by linarith only [hB])
  linarith only [(abs_le.mp hR').1]

set_option maxHeartbeats 1000000 in
/-- The genuine adjacency mode supplies the signed column tests
uniformly over all physical labels. -/
theorem native_perron_uniform_delayed_label_inputs [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L B Δ p : ℝ}
    (hD : 0<forestActualMeanDegree univ G) (hL : 0≤L)
    (hThin : L≤forestActualMeanDegree univ G/6) (hSpec : forestSpectralOpOK univ G (L^2))
    (hΔ0 : 0≤Δ) (hΔ : ∀ x,degreeReal G x≤Δ)
    (hΔD : Δ≤2*forestActualMeanDegree univ G)
    (hB0 : 0≤B) (hB : ∀ x y,codegreeOff G x y≤B) (hp : 0≤p)
    (s : ℕ)
    (hMix : ((3*L)/(forestActualMeanDegree univ G))^s*Real.sqrt (Fintype.card V:ℝ)≤1) :
    ∃ Λ : ℝ, ∃ φ : V→ℝ,
      let D := forestActualMeanDegree (univ : Finset V) G
      let C := 2*(2^s+2:ℝ)
      let A := ((Λ^2+Δ)/(Fintype.card V:ℝ))*C
      let F := B+A*C
      (∑ x,(φ x)^2)=(Fintype.card V:ℝ) ∧
      D≤Λ ∧
      (∀ x,|φ x|≤C) ∧
      (∀ x,hostStep G 1 φ x=Λ*φ x) ∧
      (∀ y,|coeff (fun x=>codegreeOff G x y) φ|≤A) ∧
      euclid (fun x=>φ x-1)≤2*euclid (fun x=>degreeReal G x-D)/(Λ-L) ∧
      Λ-D≤(euclid (fun x=>degreeReal G x-D))^2/((Fintype.card V:ℝ)*(Λ-L)) ∧
      (∀ x y,|finitePotential G p (codegreeResidual G φ x) s y|≤ F*(∑ i∈range s,(p*Δ)^i)) ∧
      (∀ x y,|(hostStep G p)^[s] (codegreeResidual G φ x) y|≤
        (3*p*L)^s*(√(Fintype.card V:ℝ)*F)) := by
  let D := forestActualMeanDegree (univ : Finset V) G
  have hSmall : L<D := by linarith
  have hL2 : L≤D/2 := by linarith
  obtain ⟨Λ,φ,hNorm,hM,hM1,hΛ,hEq,hE,hCorr,hGap⟩ :=
    native_perron_normed_physical_exists G hL hSpec hSmall
  have hΛ0 : 0<Λ := hD.trans_le hΛ
  let q := Λ⁻¹
  let ω := 3*q*L
  let C := 2*(2^s+2:ℝ)
  let A := ((Λ^2+Δ)/(Fintype.card V:ℝ))*C
  let F := B+A*C
  have hC : 0≤C := by dsimp [C]; positivity
  have hA : 0≤A := by dsimp only [A]; positivity
  have hF : 0≤F := by dsimp only [F]; positivity
  have hM2 := native_perron_normalized_mean_at_least_half G hD hL hΛ hThin hSpec hE
  have hq : 0≤q := inv_nonneg.mpr hΛ0.le
  have hqΛ : q*Λ=1 := inv_mul_cancel₀ hΛ0.ne'
  have hqΔ : q*Δ≤2 := by
    have h := mul_le_mul_of_nonneg_left (hΔD.trans (mul_le_mul_of_nonneg_left hΛ (by norm_num : (0:ℝ)≤2))) hq
    nlinarith only [h,hqΛ]
  have hω : 0≤ω := by dsimp only [ω]; positivity
  have hωD : ω≤(3*L)/D := by
    change 3*Λ⁻¹*L≤_
    have h := mul_le_mul_of_nonneg_right (inv_anti₀ hD hΛ) (by positivity : 0≤3*L)
    simpa only [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using h
  have hΩ : ω^s*Real.sqrt (Fintype.card V:ℝ)≤1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hω hωD _) (Real.sqrt_nonneg _)).trans hMix
  have hPoint (x : V) : |φ x|≤C := by
    have hh := native_perron_pointwise_from_power G q Λ ω Δ φ hq hqΛ hω hΔ0 hEq hM hM1 hNorm hΔ
      (fun f hf=>(hGap q hq f hf hL2).trans_eq (by unfold ω; ring)) s x
    apply hh.trans
    apply (div_le_iff₀ hM).mpr
    have hq' := pow_le_pow_left₀ (mul_nonneg hq hΔ0) hqΔ s
    have hR := mul_le_mul_of_nonneg_left hM2 hC
    change (q*Δ)^s+2*ω^s*Real.sqrt (Fintype.card V:ℝ)≤C*hostMean φ
    unfold C at hR ⊢
    nlinarith only [hq',hΩ,hR]
  have hN : 0<(Fintype.card V:ℝ) := by exact_mod_cast (show 0<Fintype.card V from Fintype.card_pos)
  have hCol (y : V) : |coeff (fun x=>codegreeOff G x y) φ|≤A := by
    rw [actual_codegree_perron_coefficient G φ Λ hEq hNorm,abs_div,abs_mul,abs_of_pos hN]
    have hNum : |Λ^2-degreeReal G y|≤Λ^2+Δ := by
      have hy : 0≤degreeReal G y := by unfold degreeReal; positivity
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg hy,abs_of_nonneg (sq_nonneg Λ)]; linarith [hΔ y])
    have he := mul_le_mul (div_le_div_of_nonneg_right hNum hN.le) (hPoint y)
      (abs_nonneg (φ y)) (by positivity : 0≤(Λ^2+Δ)/(Fintype.card V:ℝ))
    convert he using 1; ring
  have hTest (x y : V) : |codegreeResidual G φ x y|≤F := by
    unfold codegreeResidual
    have hc : 0≤codegreeOff G y x := by unfold codegreeOff; split <;> positivity
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hc,abs_mul]
    exact add_le_add (hB y x) (mul_le_mul (hCol x) (hPoint y) (abs_nonneg _) hA)
  have hh (x : V) : hostStep G p φ x=(p*Λ)*φ x := by
    rw [native_host_step_scale]
    change p*hostStep G 1 φ x=_
    rw [hEq,mul_assoc]
  have hTest' := actual_late_codegree_tests_uniform G φ p (p*Λ) (3*p*L) Δ F hp (by positivity)
    hΔ0 hF (by unfold hostDot; simpa only [←pow_two,hNorm] using hN) hΔ hh
    (fun f hf=>(hGap p hp f hf hL2).trans_eq (by ring)) hTest s
  exact ⟨Λ,φ,hNorm,hΛ,hPoint,hEq,hCol,hE,hCorr,hTest'.1,hTest'.2⟩

#print axioms native_perron_uniform_delayed_label_inputs
end
end JSP960.CriticalQuery.FixedSample
