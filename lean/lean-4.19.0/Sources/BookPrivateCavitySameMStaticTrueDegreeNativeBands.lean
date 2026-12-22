module

public import BookPrivateCavitySameMStaticTrueDegreeBiasSpectral
public import BookPrivateCavitySameMStaticPositiveT4NativeTerminalCap
public import CriticalQueryTrueResidualForestTerminalSpectralHoles
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset JSP960.CriticalQuery.FixedSample
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.TerminalDegreeAdaptive
open scoped Classical Topology
noncomputable section

def degreeEnergySpectralExponent : ℝ := forestTerminalHoleBeta/12

theorem degree_energy_spectral_exponent_pos : 0<degreeEnergySpectralExponent :=
  div_pos forest_terminal_hole_beta_pos (by norm_num)

def degreeEnergyNativeWindowBad (n : ℕ) (r : ActualRank (physicalCompleteOffers n)) : Bool :=
  nativeTerminalDegreeBad n ((0.70:ℝ)*Real.sqrt n) ((0.715:ℝ)*Real.sqrt n)
    (actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r)

def degreeEnergyNativeSpectralBad (n : ℕ) (r : ActualRank (physicalCompleteOffers n)) : Bool :=
  decide (¬forestSpectralOpOK univ (terminalSampleHost n r)
    ((Real.sqrt (n:ℝ)*(n:ℝ)^(-degreeEnergySpectralExponent))^2))

theorem degree_energy_native_window_tail (k : ℝ) (hk : 0≤k) :
    ∀ᶠ n : ℕ in atTop,prob (t4RankN n) (degreeEnergyNativeWindowBad n)≤2*(n:ℝ)^(-k) := by
  filter_upwards [native_terminal_uniform_degree_fixed k hk] with n h
  have hE := actual_rank_terminal_query_eq_uniform_deletion (physicalCompleteOffers n)
    (physicalCompleteGraph n) (completeInitial_nodup n)
    (nativeTerminalDegreeBad n ((0.70:ℝ)*Real.sqrt n) ((0.715:ℝ)*Real.sqrt n))
    (physicalCompleteGraph n).length le_rfl
  rw [←hE] at h
  exact h

theorem degree_energy_native_spectral_comparison :
    ∀ᶠ n : ℕ in atTop,
    13*((n:ℝ)*t4Nominal n)^2*(n:ℝ)^(-forestTerminalHoleBeta/3) ≤
      (Real.sqrt (n:ℝ)*(n:ℝ)^(-degreeEnergySpectralExponent))^2 := by
  let β := forestTerminalHoleBeta
  have hR := ((tendsto_rpow_neg_atTop (show 0<β/6 by
    exact div_pos forest_terminal_hole_beta_pos (by norm_num))).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_le_const (show 0<(2/13:ℝ) by norm_num)
  filter_upwards [hR,eventually_ge_atTop (1:ℕ)] with n h hn
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hd : ((n:ℝ)*t4Nominal n)^2=(n:ℝ)/2 := by
    rw [native_degree_nominal_exact hn,nativeDegreeScale,Real.sq_sqrt (by positivity)]
  rw [hd,mul_pow,Real.sq_sqrt hn0.le]
  rw [←Real.rpow_natCast ((n:ℝ)^(-degreeEnergySpectralExponent)) 2,←Real.rpow_mul hn0.le]
  norm_num only [Nat.cast_ofNat]
  have hF : (n:ℝ)^(-forestTerminalHoleBeta/3)=
      (n:ℝ)^(-degreeEnergySpectralExponent*2)*(n:ℝ)^(-(β/6)) := by
    rw [←Real.rpow_add hn0]
    congr 1
    dsimp only [β,degreeEnergySpectralExponent]
    ring
  rw [hF]
  change (n:ℝ)^(-(β/6))≤2/13 at h
  let b := (n:ℝ)^(-degreeEnergySpectralExponent*2)
  change 13*((n:ℝ)/2)*(b*(n:ℝ)^(-(β/6)))≤(n:ℝ)*b
  calc
    _ = (13*((n:ℝ)/2)*b)*(n:ℝ)^(-(β/6)) := by ring
    _ ≤ (13*((n:ℝ)/2)*b)*(2/13) := mul_le_mul_of_nonneg_left h (by dsimp [b]; positivity)
    _ = _ := by ring

theorem degree_energy_native_spectral_tail :
    ∀ᶠ n : ℕ in atTop,prob (t4RankN n) (degreeEnergyNativeSpectralBad n)≤
      7*forestTerminalHoleConstant*(n:ℝ)^(-forestTerminalHoleBeta) := by
  filter_upwards [forest_terminal_all_large_holes_power,degree_energy_native_spectral_comparison,
    eventually_ge_atTop (8:ℕ)] with n hTail hRate hn
  refine (sum_le_sum (fun r hr=>?_)).trans hTail
  by_cases hGood : ∀ H : Finset (Fin n), 8≤H.card → n≤2*H.card →
    (∀ f : Fin n→ℝ,forestSq H
      (forestKernelApply H (fun x y=>forestAdjMatrix (terminalSampleHost n r) x y-
        (forestActualMeanDegree univ (terminalSampleHost n r))/(n:ℝ)) f)≤
      (13*((n:ℝ)*t4Nominal n)^2*(n:ℝ)^(-forestTerminalHoleBeta/3))*forestSq H f) ∧
    ∃ K⊆H,(∀ x∈K,(n:ℝ)*t4Nominal n/8≤forestHostDegree K (forestAdjMatrix (terminalSampleHost n r)) x) ∧
      ((H\K).card:ℝ)≤3328*(H.card:ℝ)*(n:ℝ)^(-forestTerminalHoleBeta/3)
  · have hLocal := (hGood univ (by simpa) (by simp; omega)).1
    have hOp : forestSpectralOpOK univ (terminalSampleHost n r)
        ((Real.sqrt (n:ℝ)*(n:ℝ)^(-degreeEnergySpectralExponent))^2) := by
      intro f
      simp only [card_univ,Fintype.card_fin]
      exact (hLocal f).trans (mul_le_mul_of_nonneg_right hRate (sum_nonneg fun _ _=>sq_nonneg _))
    have hFalse : degreeEnergyNativeSpectralBad n r=false :=
      decide_eq_false (not_not_intro hOp)
    rw [ite_eq_right (not_not_intro hGood),hFalse]
    simp [bit]
  · rw [ite_eq_left hGood]
    cases h : degreeEnergyNativeSpectralBad n r
    · simp only [bit,Bool.false_eq_true,ite_false,mul_zero]
      exact (t4RankN n).weight_nonneg r hr
    · simp [bit,t4RankN]
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
