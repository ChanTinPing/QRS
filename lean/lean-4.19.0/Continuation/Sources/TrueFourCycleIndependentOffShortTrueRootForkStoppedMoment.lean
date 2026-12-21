module

public import TrueFourCycleIndependentOffShortTrueRootForkStoppedCount
public import TrueFourCycleIndependentOffShortSoleAliasActualOldHarmonic
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators ENNReal Topology
noncomputable section

def offShortTrueRootForkCoeffScale (a b : ℕ) : ℝ := 4*2^(1+2*(a+b))

/-- The whole literal root-fork coefficient mass is stopped on the
same accepted prefix as the other ordinary sectors. Its comparison
budget uses the already paid old-tip harmonic with only a fixed constant. -/
theorem off_short_true_root_fork_actual_stopped_moment (L a b : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,∃ D : ℕ,
      ∀ d≥D+(a+b)+1,∀ (base : Offer) (dial : ℝ),dial∈Icc (0:ℝ) 1 →
      guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
        (fun G=>∑ z∈offShortTrueRootForkRoster N d L a b G base,
          |degreeGateNativeMarkedCoefficient N d G 1 dial z|)
        i 0 (physicalCompleteGraph N)≤offShortTrueRootForkCoeffScale a b*offShortOldStoppedWidth L a b N i := by
  have hκ : 0<2*offDeepEta := by norm_num [offDeepEta]
  have hBig := ((tendsto_rpow_atTop hκ).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)).eventually_ge_atTop
      (Real.exp 2)
  filter_upwards [off_short_true_root_fork_actual_uniform_cal L,
    off_short_true_root_fork_stopped_count a b,hBig,eventually_ge_atTop (12:ℕ)] with N hCal hCount hNbig hN
  intro i hi
  obtain ⟨D,hD⟩ := hCal i hi
  refine ⟨D,?_⟩
  intro d hd base dial hDial
  let h := wheelCutDensity N (lowerCommonM₀ N) i
  let S := degreeGateNormHorizon h
  let q := degreeGateModelQ h 1
  let m := a+b
  let A : ℝ := 2*2^(1+2*m)*q*
    (h⁻¹^m*((m.choose a:ℝ)*S^m/(m.factorial:ℝ)))
  have hi' : i≤actualCut offDeepEta N := by
    rw [←show sharedCutEta=offDeepEta by norm_num [sharedCutEta,offDeepEta]]
    exact hi
  have hLo := (wheel_integerCut_corridor hN (show 0≤offDeepEta by norm_num [offDeepEta])
    (show offDeepEta≤1/2 by norm_num [offDeepEta]) i hi').2.2.1
  have hp : 0<h := (Real.exp_pos 2).trans_le (hNbig.trans hLo)
  have hS : 1≤S := by
    have hExp : Real.exp 2≤1+2*h := by
      have hh := hNbig.trans hLo
      change Real.exp 2≤h at hh
      linarith
    have hLog := Real.log_le_log (Real.exp_pos 2) hExp
    rw [Real.log_exp] at hLog
    unfold S degreeGateNormHorizon
    linarith
  have hS₀ : 0≤S := (by norm_num : (0:ℝ)≤1).trans hS
  have hq : 0≤q := by unfold q degreeGateModelQ; positivity
  have hA : 0≤A := by unfold A; positivity
  let w := ENNReal.ofReal dial
  letI : Fact (w≤1) := ⟨by unfold w; simpa using ENNReal.ofReal_le_ofReal hDial.2⟩
  have hw : w.toReal=dial := ENNReal.toReal_ofReal hDial.1
  refine (off_fresh_short_guarded_host_mono_at_terminal (physicalCompleteOffers N)
    (offShortReleaseGood N) _ (fun G=>A*((offShortTrueRootForkRoster N d L a b G base).card:ℝ))
    0 i (physicalCompleteGraph N) ?_).trans ?_
  · intro G hg
    have hg' : offShortReleaseGood N i G := by simpa using hg
    change _ ≤ A*((offShortTrueRootForkRoster N d L a b G base).card:ℝ)
    rw [mul_comm A,←nsmul_eq_mul,←Finset.sum_const]
    apply Finset.sum_le_sum
    intro z hz
    have hh := off_short_true_root_fork_clock_abs N d D a b G h hp w
      (by omega) (by omega) (hD G hg' w) z
      (off_short_true_root_fork_roster_native N d L a b G base hz)
    rw [hw] at hh
    exact hh
  · rw [guardedHostMean_mul]
    refine (mul_le_mul_of_nonneg_left (hCount i hi d L base) hA).trans ?_
    have hCancel : h⁻¹^m*h^m=1 := by rw [←mul_pow,inv_mul_cancel₀ hp.ne',one_pow]
    have hExact : A*(2*((N:ℝ)*h^(1+a+b)))=
        offShortTrueRootForkCoeffScale a b*q*(m.choose a:ℝ)*
          (S^m/(m.factorial:ℝ))*((N:ℝ)*h) := by
      rw [show 1+a+b=m+1 by dsimp [m]; omega,pow_succ]
      unfold A offShortTrueRootForkCoeffScale
      calc
        _ = (4*2^(1+2*m)*q*(m.choose a:ℝ)*(S^m/(m.factorial:ℝ))*((N:ℝ)*h))*
            (h⁻¹^m*h^m) := by ring
        _ = _ := by rw [hCancel,mul_one]
    rw [hExact]
    have hFac : (1:ℝ)≤(m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hPow : S^m/(m.factorial:ℝ)≤S^(1+a+b) := by
      refine (div_le_self (pow_nonneg hS₀ _) hFac).trans ?_
      rw [show 1+a+b=m+1 by dsimp [m]; omega,pow_succ]
      exact le_mul_of_one_le_right (pow_nonneg hS₀ _) hS
    have hCap : (1:ℝ)≤(offShortReleaseOldCap L N:ℝ) := by
      exact_mod_cast (show 1≤offShortReleaseOldCap L N by unfold offShortReleaseOldCap; omega)
    have hFee : (1:ℝ)≤72*Real.exp 2*(offShortReleaseOldCap L N:ℝ) := by
      have hE : 1≤Real.exp 2 := Real.one_le_exp (by norm_num)
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) hE) hCap
    have ht := hPow.trans (le_mul_of_one_le_left (pow_nonneg hS₀ (1+a+b)) hFee)
    unfold offShortOldStoppedWidth
    let c := offShortTrueRootForkCoeffScale a b*q*(m.choose a:ℝ)*((N:ℝ)*h)
    have hc : 0≤c := by unfold c offShortTrueRootForkCoeffScale; positivity
    calc
      _ = c*(S^m/(m.factorial:ℝ)) := by unfold c; ring
      _ ≤ c*((72*Real.exp 2*(offShortReleaseOldCap L N:ℝ))*S^(1+a+b)) :=
        mul_le_mul_of_nonneg_left ht hc
      _ = _ := by unfold c m; ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
