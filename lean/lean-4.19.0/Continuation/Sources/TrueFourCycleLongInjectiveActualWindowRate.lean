module

public import TrueFourCycleLongInjectiveActualWindowMajorant
public import TrueFourCycleLongInjectiveActualSpectralWidth
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Real Asymptotics JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.TerminalDegreeAdaptive JSP960.RemovalTerminalLaw
open scoped Topology
noncomputable section

/-- At the literal accepted log window the link count error gains a
positive power beyond its natural row fluctuation scale, uniformly in i. -/
theorem eventually_longInjective_actual_window_rate (q : ℕ) (K : ℝ) (hK : 0≤K)
    (e : ℝ) (he : 0<e) (heg : e<longInjectiveGamma) :
    ∀ᶠ N : ℕ in atTop, ∀ i≤sharedBFLH N,
      let h := sharedBFLD N i
      let J := longInjectiveMiddleLogCut N K
      let ξ := longInjectiveLinkWindowError N i q J
      longInjectiveDelta N i∈Set.Icc 0 (1/2:ℝ) ∧
      0≤longInjectiveDegreeRelative N i ∧ longInjectiveDegreeRelative N i≤1/2 ∧
      longInjectiveLinkBaseError N i q≤1 ∧ (J:ℝ)*longInjectiveDelta N i≤1/2 ∧
      ξ≤1 ∧ Real.sqrt h*ξ≤(N:ℝ)^(longInjectiveSlack+e) := by
  let C := (36*Real.exp 2+K)/Real.log 2
  let B : ℝ := 2*(2*(q:ℝ)*3^q+1+4*(C+1)+129)
  let W := bflSignedWeight canonicalBFLM 1 0
  have hW : 0<W := longInjective_weight_pos
  have hC : 0≤C := by unfold C; exact div_nonneg (by positivity) (Real.log_pos (by norm_num)).le
  have hB : 0<B := by unfold B; positivity
  have hLo := (isLittleO_log_rpow_atTop he).bound
    (show 0<1/(2*B*W) by positivity)
  have hLog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hLo,
    hLog.eventually_ge_atTop 1,eventually_ge_atTop (12:ℕ)] with N hLo hL hn
  intro i hi h J ξ
  let x := (N:ℝ)
  let δ := longInjectiveDelta N i
  have hx : 0<x := by unfold x; exact_mod_cast (show 0<N by omega)
  have hx1 : 1≤x := by unfold x; exact_mod_cast (show 1≤N by omega)
  have hL0 : 0≤Real.log x := by linarith
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hL0,
    abs_of_nonneg (Real.rpow_nonneg hx.le _)] at hLo
  have hLg : B*(1+Real.log x)*W≤x^e := by
    have hR := mul_le_mul_of_nonneg_left hLo (show 0≤2*B*W by positivity)
    have hT : (2*B*W)*(1/(2*B*W)*x^e)=x^e := by field_simp [hB.ne',hW.ne']
    rw [hT] at hR
    have hX := mul_le_mul_of_nonneg_left (show 1+Real.log x≤2*Real.log x by linarith) (show 0≤B*W by positivity)
    nlinarith only [hR,hX]
  obtain ⟨hδN,hDegree,hξ⟩ := longInjective_actual_window_majorant N i q K hn hi hK
  have hδ : 0≤δ := (by positivity : 0≤1/x).trans hδN
  have hδU : δ≤W*x^(-longInjectiveGamma) :=
    mul_le_mul_of_nonneg_left
      (sharedBFL_zeta_bound (M:=canonicalBFLM) (γ:=longInjectiveGamma) hn hi (by norm_num [canonicalBFLM])).2 hW.le
  have hξU : ξ≤1 := by
    calc
      _ ≤ B*(1+Real.log x)*δ := hξ
      _ ≤ B*(1+Real.log x)*(W*x^(-longInjectiveGamma)) :=
        mul_le_mul_of_nonneg_left hδU (by positivity)
      _ = (B*(1+Real.log x)*W)*x^(-longInjectiveGamma) := by ring
      _ ≤ x^e*x^(-longInjectiveGamma) :=
        mul_le_mul_of_nonneg_right hLg (Real.rpow_nonneg hx.le _)
      _ = x^(e-longInjectiveGamma) := by rw [←Real.rpow_add hx]; congr 1
      _ ≤ 1 := by simpa using (Real.rpow_le_rpow_of_exponent_le hx1 (show e-longInjectiveGamma≤0 by linarith))
  have hQ : 0≤(2*(q:ℝ)*3^q+1)*δ := mul_nonneg (by positivity) hδ
  have hJ : 0≤(J:ℝ)*δ := mul_nonneg (Nat.cast_nonneg _) hδ
  have hδQ : δ≤(2*(q:ℝ)*3^q+1)*δ := by
    apply le_mul_of_one_le_left hδ
    have : 0≤(2*(q:ℝ)*3^q) := by positivity
    linarith
  change 2*((2*(q:ℝ)*3^q+1)*δ+4*(J:ℝ)*δ+longInjectiveDegreeRelative N i)≤1 at hξU
  refine ⟨⟨hδ,by linarith only [hδQ,hQ,hJ,hDegree,hξU]⟩,hDegree,?_,?_,?_,hξU,?_⟩
  · linarith only [hQ,hJ,hDegree,hξU]
  · unfold longInjectiveLinkBaseError
    linarith only [hQ,hJ,hDegree,hξU]
  · linarith only [hQ,hJ,hDegree,hξU]
  · have hp := longInjective_density_pos hn hi
    have hS : Real.sqrt h=Real.sqrt x*sharedBFLp N i := by
      change Real.sqrt (x*(sharedBFLp N i)^2)=_
      rw [Real.sqrt_mul hx.le,Real.sqrt_sq_eq_abs,abs_of_pos hp]
    have hP : Real.sqrt h*δ=W*x^longInjectiveSlack := by
      unfold δ
      rw [hS,longInjective_delta_exact hn hi]
      change (Real.sqrt x*sharedBFLp N i)*(W*x^longInjectiveSlack/(Real.sqrt x*sharedBFLp N i))=_
      field_simp [(Real.sqrt_pos.2 hx).ne',hp.ne']
    calc
      _ ≤ Real.sqrt h*(B*(1+Real.log x)*δ) := mul_le_mul_of_nonneg_left hξ (Real.sqrt_nonneg _)
      _ = (B*(1+Real.log x)*W)*x^longInjectiveSlack := by
        rw [show Real.sqrt h*(B*(1+Real.log x)*δ)=B*(1+Real.log x)*(Real.sqrt h*δ) by ring,hP]
        ring
      _ ≤ x^e*x^longInjectiveSlack :=
        mul_le_mul_of_nonneg_right hLg (Real.rpow_nonneg hx.le _)
      _ = _ := by rw [←Real.rpow_add hx,add_comm]
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
