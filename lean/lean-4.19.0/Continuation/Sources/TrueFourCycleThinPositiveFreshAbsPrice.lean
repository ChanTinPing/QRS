module

public import TrueFourCycleThinPositiveFreshHost
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Interval
noncomputable section

def offThinPositiveRetainedClockBound (S : ℝ) (J L : ℕ) : ℝ :=
  let E := ((2:ℝ)^(J+1))⁻¹*Real.exp (4*S)
  let D := ((2:ℝ)^(J+1))⁻¹*Real.exp (2*S)
  S*(1+E)*((1+D)^2+((L+1:ℕ):ℝ)^2*(1+S)^(2*L))+
    ((2:ℝ)^J)⁻¹*(2*S*Real.exp (4*S))

theorem off_thin_positive_retained_clock_bound (S : ℝ) (hS : 0≤S) (J L : ℕ) (hL : L≤J) :
    |∑ w∈offThinForkLongRetained J L,offThinForkLayoutTerm S w|≤
      offThinPositiveRetainedClockBound S J L := by
  let C := offThinSignedForkCube S (J+1) (J+1)-offThinSignedForkCube S (J+1) (L+1)
  let A := ∑ w∈offThinForkLongRetained J L,offThinForkLayoutTerm S w
  have hA : A=C+(A-C) := by ring
  calc
    |A| = |C+(A-C)| := congrArg abs hA
    _ ≤ |C|+|A-C| := abs_add_le _ _
    _ ≤ offThinPositiveRetainedClockBound S J L := by
      rw [abs_sub_comm A C]
      apply add_le_add
      · exact off_thin_signed_fork_cube_diff_bound S hS (J+1) J L
      · exact off_thin_fork_retained_rectangle_error J L hL S hS

theorem off_thin_integrated_signed_abs_half (F : ℝ→ℝ) (hF : Continuous F)
    (P : ℝ) (hBound : ∀ b∈Icc (0:ℝ) 1,|F b|≤P) :
    |∫ b in (0:ℝ)..1,(1-b)*F b|≤P/2 := by
  have hI : Continuous (fun b : ℝ => (1-b)*F b) := (continuous_const.sub continuous_id).mul hF
  have hB : IntervalIntegrable (fun b : ℝ=>(1-b)*P) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable _ _
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  have hUpper := intervalIntegral.integral_mono_on zero_le_one
    (hI.abs.intervalIntegrable _ _) hB (fun b hb=>by
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hb.2)]
      exact mul_le_mul_of_nonneg_left (hBound b hb) (sub_nonneg.mpr hb.2))
  have hPoly : (∫ b in (0:ℝ)..1,(1-b)*P)=P/2 := by
    have hDiff (b : ℝ) : HasDerivAt (fun t=>P*(t-t^2/2)) ((1-b)*P) b := by
      convert (((hasDerivAt_id b).sub (((hasDerivAt_id b).pow 2).div_const 2)).const_mul P) using 1
      · funext t
        simp [div_eq_mul_inv]
      · simp only [id_eq]
        ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (by fun_prop) (fun b _=>hDiff b) hB]
    ring
  exact hUpper.trans_eq hPoly

/-- Absolute value of one native sector after all same-host marks
and the original signed dial have been summed. The only remaining
combinatorial price here is the literal physical selector count. -/
theorem off_thin_positive_fresh_host_abs_price
    (N i d L : ℕ) (G : Graph) (base : Offer)
    (hReady : offThinAtomCleanCoeffReady N i G d) (hL : L≤longInjectiveMiddleLogCut N 10)
    (μ ε K : ℝ) (hμ : 0≤μ) (hε : 0≤ε) (hK : 0≤K)
    (hh : 0<sharedBFLD N i) (hδ : 0≤longInjectiveDelta N i) :
    let J := longInjectiveMiddleLogCut N 10
    let h := sharedBFLD N i
    let η := 20000*((J+1:ℕ):ℝ)*((N:ℝ)^offLongRootV)^3*longInjectiveDelta N i
    let Q := degreeGateModelQ h 1
    let S := degreeGateNormHorizon h
    let R := offThinForkLongRetained J L
    let T := liveProposals (physicalCompleteOffers N) G
    (∀ e∈G.toFinset, |offShortReleaseActualGradient N base G e|≤K) →
    (∀ e∈G.toFinset,∀ w∈R,
      |((offThinPositiveFreshRootRoster N d J G base e w).card:ℝ)-μ*h^(offThinForkTotal w+1)*2^w.1|≤
        ε*(μ*h^(offThinForkTotal w+1)*2^w.1)) →
    |offThinPositiveFreshNativeScore N d J L G base|≤
      (G.toFinset.card:ℝ)*K*Q*μ*
        (offThinPositiveRetainedClockBound S J L+(ε+η*(1+ε))*(S*Real.exp (2*S)))/(2*T.card) := by
  intro J h η Q S R T hGrad hCount
  let P := Q*μ*
    (offThinPositiveRetainedClockBound S J L+(ε+η*(1+ε))*(S*Real.exp (2*S)))
  let W (e : Edge) (b : ℝ) := ∑ w∈R,∑ z∈offThinPositiveFreshRootRoster N d J G base e w,
    degreeGateNativeMarkedCoefficient N d G 1 b z
  have hS : 0≤S := by
    unfold S degreeGateNormHorizon
    exact div_nonneg (Real.log_nonneg (by change 1≤1+2*sharedBFLD N i; linarith)) (by norm_num)
  have hQ : 0≤Q := by unfold Q degreeGateModelQ; positivity
  have hη : 0≤η := by unfold η; positivity
  have hP : 0≤P := by
    unfold P offThinPositiveRetainedClockBound
    positivity
  have hBound (e : Edge) (he : e∈G.toFinset) (b : ℝ) (hb : b∈Icc (0:ℝ) 1) :
      |W e b|≤P := by
    let D := ∑ w∈R,offThinForkLayoutTerm S w
    have hRoot := off_thin_positive_fresh_root_price N i d L G base e hReady b hb μ ε
      hμ hε hh hδ (hCount e he)
    have hClock := off_thin_positive_retained_clock_bound S hS J L hL
    have hEq : W e b=(W e b-Q*μ*D)+Q*μ*D := by ring
    rw [hEq]
    have hMain : |Q*μ*D| ≤ Q*μ*offThinPositiveRetainedClockBound S J L := by
      rw [abs_mul,abs_of_nonneg (mul_nonneg hQ hμ)]
      exact mul_le_mul_of_nonneg_left hClock (mul_nonneg hQ hμ)
    refine ((abs_add_le _ _).trans (add_le_add hRoot hMain)).trans_eq ?_
    unfold P
    ring
  have hContinuous (e : Edge) : Continuous (W e) :=
    continuous_finsetSum _ (fun w _=>continuous_finsetSum _
      (fun z _=>longInjective_native_mark_dial_continuous N d G 1 z))
  rw [off_thin_positive_fresh_native_score_roster,abs_div,Nat.abs_cast]
  change |∑ e∈G.toFinset,offShortReleaseActualGradient N base G e*
      (∫ b in (0:ℝ)..1,(1-b)*W e b)|/(T.card:ℝ)≤_
  have hH : |∑ e∈G.toFinset,offShortReleaseActualGradient N base G e*
      (∫ b in (0:ℝ)..1,(1-b)*W e b)|≤(G.toFinset.card:ℝ)*(K*(P/2)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [←show (∑ _e∈G.toFinset,K*(P/2))=(G.toFinset.card:ℝ)*(K*(P/2)) by
      simp [nsmul_eq_mul] ]
    refine Finset.sum_le_sum (fun e he=>?_ )
    rw [abs_mul]
    exact mul_le_mul (hGrad e he) (off_thin_integrated_signed_abs_half (W e) (hContinuous e)
      P (hBound e he)) (abs_nonneg _) hK
  refine (div_le_div_of_nonneg_right hH (Nat.cast_nonneg _)).trans_eq ?_
  have hHalf : (G.toFinset.card:ℝ)*(K*(P/2))=((G.toFinset.card:ℝ)*K*P)/2 := by ring
  rw [hHalf,div_div]
  unfold P
  ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
