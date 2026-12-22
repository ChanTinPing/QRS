module

public import TrueFourCycleEffectiveSignedResourceProxyPathActualRankPrivateTerminalL2
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset Real JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.BookSingleSurvival.IntegerCut
open scoped Classical BigOperators Topology
noncomputable section

/-- The same-witness repeated-diagonal bill is o(n); the decisive
power is the actual thin cutoff D ≥ n^(2η), not the terminal degree. -/
theorem effective_proxy_actual_square_rate_small {v : ℝ}
    (hv : 0<v) (hvε : v≤canonicalBFLGamma/10000) :
    ∀ ε>0,∀ᶠ n : ℕ in atTop,
      6*(n:ℝ)^(1/1000+7/8:ℝ)+8910*effectiveLinkPhysicalProfile (lowerCommonD n) 1*
        (lowerCommonD n)^(-(1/4):ℝ)*(n:ℝ)^(1+4*v)≤ε*(n:ℝ) := by
  intro ε hε
  let d := 3*sharedCutEta/2-4*v
  have hd : 0<d := by
    have h := hvε
    norm_num [canonicalBFLGamma,canonicalBFLM] at h
    unfold d
    norm_num [sharedCutEta]
    linarith
  have hv₀ : 0<(1-(1/1000+7/8):ℝ) := by norm_num
  have hCast := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)
  have hD₁ := ((tendsto_rpow_neg_atTop hv₀).comp hCast).const_mul (6:ℝ)
  have hD₂ := ((tendsto_rpow_neg_atTop hd).comp hCast).const_mul (8910:ℝ)
  have hLim := hD₁.add hD₂
  simp only [mul_zero,add_zero] at hLim
  filter_upwards [hLim.eventually_le_const hε,eventually_ge_atTop (12:ℕ)] with n hSmall hn
  let N := (n:ℝ)
  let D := lowerCommonD n
  have hn0 : 0<N := by unfold N; exact_mod_cast (show 0<n by omega)
  have hD : N^(2*sharedCutEta)≤D :=
    (integer_cut_polynomial_corridor (by norm_num [sharedCutEta] : 0≤sharedCutEta)
      (by norm_num [sharedCutEta] : sharedCutEta≤1/2) hn).2.2.1
  have hD₀ : 0<D := (Real.rpow_pos_of_pos hn0 _).trans_le hD
  have hQ : effectiveLinkPhysicalProfile D 1≤D^(-(1/2):ℝ) := by
    unfold effectiveLinkPhysicalProfile
    rw [Real.rpow_neg hD₀.le,←Real.sqrt_eq_rpow,←one_div]
    apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr hD₀)
    exact Real.sqrt_le_sqrt (by nlinarith only [hD₀.le])
  have hP : D^(-(3/4):ℝ)≤N^(-(3*sharedCutEta/2):ℝ) := by
    have H := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn0 (2*sharedCutEta))
      hD (by norm_num : -(3/4:ℝ)≤0)
    rw [←Real.rpow_mul hn0.le] at H
    convert H using 1
    congr 1
    ring
  have hMid : effectiveLinkPhysicalProfile D 1*D^(-(1/4):ℝ)≤N^(-(3*sharedCutEta/2):ℝ) := by
    refine (mul_le_mul_of_nonneg_right hQ (Real.rpow_nonneg hD₀.le _)).trans ?_
    rw [←Real.rpow_add hD₀,show -(1/2:ℝ)+ -(1/4:ℝ)= -(3/4:ℝ) by norm_num]
    exact hP
  have hS₁ : 6*N^(1/1000+7/8:ℝ)=(6*N^(-(1-(1/1000+7/8)):ℝ))*N := by
    symm
    calc
      _ = 6*(N^(-(1-(1/1000+7/8)):ℝ)*N^(1:ℝ)) := by rw [Real.rpow_one];ring
      _ = _ := by rw [←Real.rpow_add hn0]; congr 2; ring
  have hS₂ : 8910*N^(-(3*sharedCutEta/2):ℝ)*N^(1+4*v)=(8910*N^(-d))*N := by
    calc
      _ = 8910*(N^(-(3*sharedCutEta/2):ℝ)*N^(1+4*v)) := by ring
      _ = 8910*(N^(-d)*N^(1:ℝ)) := by
        rw [←Real.rpow_add hn0,←Real.rpow_add hn0]
        unfold d
        congr 2
        ring
      _ = _ := by rw [Real.rpow_one];ring
  calc
    _ ≤ 6*N^(1/1000+7/8:ℝ)+8910*N^(-(3*sharedCutEta/2):ℝ)*N^(1+4*v) := by
      apply add_le_add_right
      rw [mul_assoc 8910 (effectiveLinkPhysicalProfile D 1)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hMid (by norm_num : (0:ℝ)≤8910)) (Real.rpow_nonneg hn0.le _)
    _ = (6*N^(-(1-(1/1000+7/8)):ℝ)+8910*N^(-d))*N := by rw [hS₁,hS₂,add_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hSmall hn0.le

#print axioms effective_proxy_actual_square_rate_small
end
end JSP960.TrueFourCycle
