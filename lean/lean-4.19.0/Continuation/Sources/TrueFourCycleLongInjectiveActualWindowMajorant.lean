module

public import TrueFourCycleLongInjectiveActualLinkWindow
public import TrueFourCycleLongInjectiveActualMiddleStep
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Real Asymptotics JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.TerminalDegreeAdaptive
open scoped Topology
noncomputable section

/-- Common upper bound, positive exponent independent of the fixed mix length.
The ceiling and the accepted-step degree correction are both retained. -/
theorem longInjective_actual_window_majorant (N i q : ℕ) (K : ℝ)
    (hn : 12≤N) (hi : i≤sharedBFLH N) (hK : 0≤K) :
    let δ := longInjectiveDelta N i
    let J := longInjectiveMiddleLogCut N K
    let C := (36*Real.exp 2+K)/Real.log 2
    let B := 2*(2*(q:ℝ)*3^q+1+4*(C+1)+129)
    1/(N:ℝ)≤δ ∧ 0≤longInjectiveDegreeRelative N i ∧
    longInjectiveLinkWindowError N i q J≤B*(1+Real.log (N:ℝ))*δ := by
  intro δ J C B
  let x := (N:ℝ)
  have hx : 0<x := by unfold x; exact_mod_cast (show 0<N by omega)
  have hx1 : 1≤x := by unfold x; exact_mod_cast (show 1≤N by omega)
  have hp := longInjective_density_pos hn hi
  have hsp : 0<Real.sqrt x*sharedBFLp N i := mul_pos (Real.sqrt_pos.2 hx) hp
  have hd : Real.sqrt x*sharedBFLp N i≤x := by
    calc
      _ ≤ Real.sqrt x*1 := mul_le_mul_of_nonneg_left
        (longInjective_p_le_one (i:=i) hn) (Real.sqrt_nonneg _)
      _ = Real.sqrt x := mul_one _
      _ ≤ x := Real.sqrt_le_iff.mpr ⟨hx.le, by nlinarith only [hx1]⟩
  have hPow : 1≤longInjectivePower N :=
    (one_le_mul_of_one_le_of_one_le longInjective_weight_one
      (Real.one_le_rpow hx1 longInjective_exponents.1.le))
  have hδx : 1/x≤δ := by
    unfold δ
    rw [longInjective_delta_exact hn hi]
    exact (div_le_div_of_nonneg_left (by norm_num) hsp hd).trans
      (div_le_div_of_nonneg_right hPow hsp.le)
  have hδ : 0≤δ := (by positivity : 0≤1/x).trans hδx
  have hLog := Real.log_nonneg hx1
  have hC : 0≤C := by unfold C; exact div_nonneg (by positivity) (Real.log_pos (by norm_num)).le
  have hJ : (J:ℝ)≤C*Real.log x+1 := by
    change ((⌈C*Real.log x⌉₊:ℕ):ℝ)≤_
    exact (Nat.ceil_lt_add_one (mul_nonneg hC hLog)).le
  have hDeg : longInjectiveDegreeRelative N i=128*Real.log x*δ+1/x := by
    unfold longInjectiveDegreeRelative longInjectiveDegreeThreshold
    change (128*x*δ*Real.log x+1)/x=_
    field_simp [hx.ne']
    ring
  refine ⟨hδx,by rw [hDeg]; positivity,?_⟩
  change 2*((2*(q:ℝ)*3^q+1)*δ+4*(J:ℝ)*δ+longInjectiveDegreeRelative N i)≤_
  rw [hDeg]
  have hJ' : (J:ℝ)*δ≤(C*Real.log x+1)*δ :=
    mul_le_mul_of_nonneg_right hJ hδ
  have hRem : 0≤(4*C+128)+(2*(q:ℝ)*3^q+6)*Real.log x := by positivity
  have hRem' := mul_nonneg hRem hδ
  unfold B
  nlinarith only [hδx,hJ',hRem']
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
