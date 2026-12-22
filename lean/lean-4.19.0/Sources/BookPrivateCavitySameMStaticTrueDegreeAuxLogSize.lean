module

public import BookPrivateCavitySameMStaticTrueDegreeAuxPoly
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.RemovalProcess JSP960.TerminalInvariants
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut
open Filter Asymptotics Real
open scoped Topology
noncomputable section

theorem degree_aux_logsize_relative {a c : ℝ}
    (hc : 0<c) (hca : 6*c≤a) (hcw : 6*c≤2*sharedCutEta) (hcm : 6*c≤1/2)
    (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ h≤lowerCommonSteps N, ∀ F : Finset Edge,
    F⊆(physicalCompleteGraph N).toFinset → (F.card:ℝ)≤K*(Real.log (N:ℝ))^2 →
    let p := degreeAuxMass N h/degreeAuxMass N 0
    let μ := degreeAuxMean (physicalCompleteOffers N) (t4ActualGood N a) (degreeAuxSeedPay F)
      h 0 ⟨physicalCompleteGraph N,false⟩
    1-(N:ℝ)^(-c)≤μ/p^(F.card:ℝ) ∧ μ/p^(F.card:ℝ)≤1+2*(N:ℝ)^(-c) := by
  have hCast : Tendsto (fun N : ℕ=>(N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := ((isLittleO_log_rpow_atTop hc).comp_tendsto hCast).bound one_pos
  have hSq := ((IsLittleO.const_mul_left (isLittleO_log_rpow_rpow_atTop (2:ℝ) hc) K).comp_tendsto hCast).bound one_pos
  have hHund := ((tendsto_rpow_atTop hc).comp hCast).eventually_ge_atTop 100
  filter_upwards [hLog,hSq,hHund,eventually_ge_atTop (12:ℕ)] with N hLog hSq hx hN
  intro h hh F hF hr
  let x : ℝ := (N:ℝ)^c
  let m := degreeAuxMass N (lowerCommonSteps N)
  have hN1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hN0 : 0<(N:ℝ) := by linarith
  have hx0 : 0<x := by dsimp [x]; positivity
  have hmM : (N:ℝ)^((1:ℝ)/2)≤m := (integer_cut_log_and_edges
    (show 0≤sharedCutEta by norm_num [sharedCutEta])
    (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) hN).1
  have hm0 : 0<m := (Real.rpow_pos_of_pos hN0 _).trans_le hmM
  have hx6 : x^6=(N:ℝ)^(6*c) := by
    unfold x
    rw [mul_comm 6 c, Real.rpow_mul hN0.le]
    exact (Real.rpow_natCast ((N:ℝ)^c) 6).symm
  have hR (z : ℝ) (hz : 6*c≤z) : x^6≤(N:ℝ)^z := by
    rw [hx6]
    exact Real.rpow_le_rpow_of_exponent_le hN1 hz
  have hinv : 1/m≤1/x^6 := div_le_div_of_nonneg_left (by norm_num) (by positivity)
    ((hR _ hcm).trans hmM)
  have hd : (N:ℝ)^(-a)≤1/x^6 := by
    rw [Real.rpow_neg hN0.le,←one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (hR _ hca)
  have hw : 1/(N:ℝ)^(2*sharedCutEta)≤1/x^6 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (hR _ hcw)
  change ‖Real.log (N:ℝ)‖ ≤ 1*‖x‖ at hLog
  change ‖K*(Real.log (N:ℝ))^(2:ℝ)‖ ≤ 1*‖x‖ at hSq
  rw [Real.rpow_two] at hSq
  have hL : Real.log (N:ℝ)≤x := (le_abs_self _).trans (by simpa [Real.norm_eq_abs,abs_of_pos hx0] using hLog)
  have hrx : (F.card:ℝ)≤x := hr.trans ((le_abs_self _).trans (by simpa [Real.norm_eq_abs,abs_of_pos hx0,abs_mul] using hSq))
  have hnum := aux_poly_numeric hx (Nat.cast_nonneg (α:=ℝ) F.card) hrx hL hm0 hinv
    (Real.rpow_nonneg hN0.le _) hd (by positivity : 0≤1/(N:ℝ)^(2*sharedCutEta)) hw
  have heq : (N:ℝ)^(-c)=1/x := by
    rw [Real.rpow_neg hN0.le, one_div]
  change 100≤x at hx
  have hOne : 1/x≤1/2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  simp only [div_eq_mul_inv,one_mul] at hnum
  obtain ⟨hmass,hm4,hdel,heps,hbeta,herr⟩ := hnum
  have ha1 : (N:ℝ)^(-a)≤1/2 := by simpa [one_div] using hdel
  have hCert := degree_aux_actual_cut_relative N h hN hh a F hF hmass hm4 ha1
    (by simpa [degreeAuxEps,div_eq_mul_inv] using heps)
    (by simpa [degreeAuxB,degreeAuxBeta,div_eq_mul_inv] using hbeta) (by
      have ht := herr.trans (by simpa only [one_div] using! hOne)
      simpa [degreeAuxErr,degreeAuxEps,degreeAuxB,degreeAuxBeta,div_eq_mul_inv] using ht)
  have hE : Real.log (N:ℝ)*degreeAuxErr N a (F.card:ℝ) m ≤ 1/x := by
    simpa [degreeAuxErr,degreeAuxEps,degreeAuxB,degreeAuxBeta,div_eq_mul_inv] using herr
  dsimp only at hCert ⊢
  rw [heq]
  have hLow : 1-1/x≤1-Real.log (N:ℝ)*degreeAuxErr N a (F.card:ℝ) m := by linarith only [hE]
  exact ⟨hLow.trans hCert.1,hCert.2.trans (by linarith only [hE])⟩
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
