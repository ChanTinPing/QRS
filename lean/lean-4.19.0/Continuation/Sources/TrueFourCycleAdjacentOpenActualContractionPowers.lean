module

-- Source only. Native powers for the four post-transfer adjacent fees.
public import TrueFourCycleAdjacentOpenLocalBoxPowerLedger
public import TrueFourCycleAdjacentOpenActualPrivateContract
public import TrueFourCycleEffectiveSignedResourceProxyPathPolylogScale
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.RemovalTerminalLaw
open JSP960.TerminalDegreeAdaptive
open scoped Topology
noncomputable section

theorem eventually_adjacent_open_actual_contraction_powers (C : ℝ) (hC : 0<C) :
    ∃ σ>0, ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let D := lowerCommonD n
      let p := lowerCommonP n
      let η := sharedCutEta
      let ε := 61481*(N^(-η/2)/Real.sqrt D)
      let G := C*nativePrefixCenterRadius n+10*p+96/D
      ∀ (J R E A M : ℝ),
        0≤J → J≤N^(51/100:ℝ) → 0≤R → R≤N^(1/100:ℝ) → 0≤E → E≤N^(1/1000+7/8:ℝ) →
        A≤4*N^(-5:ℝ)+18300*N^(3/2:ℝ)*Real.sqrt D*(1+Real.log N)^10*(ε+D⁻¹) →
        0≤M → M≤1585*N^((3/2:ℝ)+σ/2) →
        8*J*R*E+42*A+(14*D^(-(1/4):ℝ))*M+G*M≤
          61673*N^((3/2:ℝ)-σ) := by
  let b := terminalUniformDegreeExponent/2
  let η := sharedCutEta
  let ρ := min (b/2) (η/2)
  let σ := min (η/8) (ρ/4)
  have hb : 0<b := div_pos terminalUniformDegreeExponent_pos (by norm_num)
  have hη : 0<η := sharedCutEta_lower_admissible.1
  have hρ : 0<ρ := lt_min (by positivity) (by positivity)
  have hσ : 0<σ := lt_min (by positivity) (by positivity)
  have hρb : 2*ρ≤b := by have H := min_le_left (b/2) (η/2); linarith
  have hρη : 2*ρ≤η := by have H := min_le_right (b/2) (η/2); linarith
  have hη₀ : η≤1/100 := by unfold η; norm_num [sharedCutEta]
  refine ⟨σ,hσ,?_⟩
  have hPoly := effective_proxy_fixed_polylog_below_small_power (768600:ℝ) 10 hσ (by norm_num)
  have hGain := eventual_const_rpow_absorption (c:=C+116) (a:= -(2*ρ)) (b:=-ρ) (by linarith)
  have hMass := eventual_const_rpow_absorption (c:=(1585:ℝ)) (a:=(3/2:ℝ)+σ/2)
    (b:=(3/2:ℝ)+σ) (by linarith)
  filter_upwards [eventually_adjacent_open_local_box_four_bills hρ,eventually_adjacent_open_actual_cut_scale,
    eventually_ge_atTop (12:ℕ),hPoly,hGain,hMass] with n hP hScale hn hPoly hGain hMass
  intro N D p η' ε G J R E A M hJ hJ' hR hR' hE hE' hA hM hM'
  rcases hScale with ⟨hN,hp,hD,_,hDL,_,_⟩
  have hN₀ : 0<N := zero_lt_one.trans_le hN
  have hLog : 0≤Real.log N := Real.log_nonneg hN
  have hε : 0≤ε := by unfold ε; positivity
  have hp' : p≤2*N^(-49/100:ℝ) := by
    have h := (integer_cut_polynomial_corridor sharedCutEta_lower_admissible.1.le
      (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) hn).2.1
    change p≤2*N^η/N^(1/2:ℝ) at h
    rw [mul_div_assoc,←Real.rpow_sub hN₀] at h
    have H := Real.rpow_le_rpow_of_exponent_le hN (show η-1/2≤ -49/100 by linarith only [hη₀])
    exact h.trans (mul_le_mul_of_nonneg_left H (by norm_num))
  have hDinv : D⁻¹≤N^(-(2*η)) := by
    rw [Real.rpow_neg hN₀.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hN₀ _) hDL
  have hG : 0≤G ∧ G≤N^(-ρ) := by
    refine ⟨by unfold G nativePrefixCenterRadius; positivity,?_⟩
    have hC' : nativePrefixCenterRadius n≤N^(-(2*ρ)) :=
      Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg hρb)
    have hP' : p≤2*N^(-(2*ρ)) :=
      hp'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN
        (by linarith only [hρη,hη₀])) (by norm_num))
    have hI' : D⁻¹≤N^(-(2*ρ)) := hDinv.trans
      (Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hη,hρη]))
    apply le_trans _ hGain
    unfold G
    rw [div_eq_mul_inv]
    nlinarith only [mul_le_mul_of_nonneg_left hC' hC.le,hP',hI']
  have hPass : 8*J*R*E≤8*N^(349/250:ℝ) := by
    have hJRE := mul_le_mul (mul_le_mul hJ' hR' hR (Real.rpow_nonneg hN₀.le _)) hE'
      hE (by positivity : 0≤N^(51/100:ℝ)*N^(1/100:ℝ))
    rw [mul_assoc 8 J R,mul_assoc 8]
    refine (mul_le_mul_of_nonneg_left hJRE (by norm_num : (0:ℝ)≤8)).trans_eq ?_
    rw [←Real.rpow_add hN₀,←Real.rpow_add hN₀]
    norm_num
  have hAgain : 168*N^(-5:ℝ)≤168*N^(349/250:ℝ) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN (by norm_num)) (by norm_num)
  have hY : 768600*(1+Real.log N)^10≤N^σ := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show 0≤1+Real.log N by positivity) ?_ 10)
      (by norm_num : (0:ℝ)≤768600)).trans hPoly
    linarith only [hLog]
  have hTrim : 42*A≤168*N^(-5:ℝ)+N^σ*N^(3/2:ℝ)*Real.sqrt D*(D⁻¹+ε) := by
    have H := mul_le_mul_of_nonneg_left hA (by norm_num : (0:ℝ)≤42)
    have hPos : 0≤N^(3/2:ℝ)*Real.sqrt D*(D⁻¹+ε) := by positivity
    have hh := mul_le_mul_of_nonneg_right hY hPos
    linarith only [H,hh]
  have hF : M≤N^σ*N^(3/2:ℝ) :=
    hM'.trans (hMass.trans_eq (by rw [←Real.rpow_add hN₀,add_comm]))
  have hX := mul_le_mul_of_nonneg_left hF
    (show 0≤14*D^(-(1/4):ℝ) by positivity)
  have hZ := mul_le_mul_of_nonneg_left hF hG.1
  have hAll : 8*J*R*E+42*A+(14*D^(-(1/4):ℝ))*M+G*M≤
      176*N^(349/250:ℝ)+N^σ*N^(3/2:ℝ)*Real.sqrt D*(D⁻¹+ε)+
        (14*D^(-(1/4):ℝ))*(N^σ*N^(3/2:ℝ))+G*(N^σ*N^(3/2:ℝ)) :=
    by linarith only [hPass,hTrim,hAgain,hX,hZ]
  simpa only [show (176:ℝ)+61497=61673 by norm_num] using
    hP (N^σ) 176 G _ ⟨Real.rpow_nonneg hN₀.le _,le_rfl⟩ (by norm_num) hG hAll

#print axioms eventually_adjacent_open_actual_contraction_powers
end
end JSP960.TrueFourCycle
