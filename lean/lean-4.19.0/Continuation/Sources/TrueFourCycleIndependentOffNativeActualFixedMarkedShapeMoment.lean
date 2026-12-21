module

public import TrueFourCycleIndependentOffNativeActualFixedMarkedShapeCount
public import TrueFourCycleIndependentOffFixedTotalClock
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Set JSP960.TrueFourCycle JSP960.TerminalDegreeAdaptive JSP960.BookPrivateCavity
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators ENNReal Topology
noncomputable section

def offNativeFixedShapeMassScale (l r k : ℕ) : ℝ :=
  2*2^(1+2*(l+(r-k)))*offNativeFixedMarkedShapeConstant l r k*
    ((l-k+(r-k)).choose (l-k):ℝ)

/-- Any fixed total positive length is paid, including the actual
nested/readback subset of this original roster. There is deliberately
no claim here for a growing geometric series in l,r,k. -/
theorem off_native_actual_fixed_marked_shape_moment
    (L l r k : ℕ) (hlk : k≤l) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,∃ D : ℕ,
    ∀ d≥D+l+r+1,∀ (_base : Offer) (dial : ℝ),dial∈Icc (0:ℝ) 1 →
    guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
      (fun G=>∑ z∈degreeGateNativeMarkedSector N d l r k G,
        |degreeGateNativeMarkedCoefficient N d G 1 dial z|)
      i 0 (physicalCompleteGraph N)≤
      offNativeFixedShapeMassScale l r k*offShortOldStoppedWidth L l (r-k) N i := by
  have hk : 0<2*offDeepEta := by norm_num [offDeepEta]
  have hBig := ((tendsto_rpow_atTop hk).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)).eventually_ge_atTop
      (Real.exp 2)
  filter_upwards [off_native_actual_fixed_marked_shape_count l r k hlk,
    off_short_true_root_fork_actual_uniform_cal L,hBig,eventually_ge_atTop (12:ℕ)]
    with N hCount hCal hLarge hN
  intro i hi
  obtain ⟨D,hD⟩ := hCal i hi
  refine ⟨D,?_⟩
  intro d hd base dial hDial
  let h := wheelCutDensity N (lowerCommonM₀ N) i
  let S := degreeGateNormHorizon h
  let u := l+(r-k)
  let q := degreeGateModelQ h 1
  let B := offNativeFixedShapeMassScale l r k
  let A : ℝ := 2*2^(1+2*u)*q*degreeGateForkMass h (l-k) (r-k) k 1
  have hi' : i≤actualCut offDeepEta N := by
    have hEta : sharedCutEta=offDeepEta := by norm_num [sharedCutEta,offDeepEta]
    rw [←hEta]
    exact hi
  have hLo := (wheel_integerCut_corridor hN (show 0≤offDeepEta by norm_num [offDeepEta])
    (show offDeepEta≤1/2 by norm_num [offDeepEta]) i hi').2.2.1
  have hp : 0<h := (Real.exp_pos 2).trans_le (hLarge.trans hLo)
  have hS : 1≤S := by
    have hExp : Real.exp 2≤1+2*h := by
      have hh := hLarge.trans hLo
      change Real.exp 2≤h at hh
      linarith
    have hLog := Real.log_le_log (Real.exp_pos 2) hExp
    rw [Real.log_exp] at hLog
    unfold S degreeGateNormHorizon
    linarith
  have hS₀ : 0≤S := (by norm_num : (0:ℝ)≤1).trans hS
  have hq : 0≤q := by unfold q degreeGateModelQ; positivity
  have hF : 0≤degreeGateForkMass h (l-k) (r-k) k 1 :=
    degree_gate_fork_mass_pos h hp _ _ _
  have hA : 0≤A := by unfold A; positivity
  let w := ENNReal.ofReal dial
  letI : Fact (w≤1) := ⟨by unfold w; simpa using ENNReal.ofReal_le_ofReal hDial.2⟩
  have hw : w.toReal=dial := ENNReal.toReal_ofReal hDial.1
  refine (off_fresh_short_guarded_host_mono_at_terminal (physicalCompleteOffers N)
    (offShortReleaseGood N) _ (fun G=>A*((degreeGateNativeMarkedSector N d l r k G).card:ℝ))
    0 i (physicalCompleteGraph N) ?_).trans ?_
  · intro G hg
    have hG : offShortReleaseGood N i G := by simpa using hg
    change _ ≤ A*((degreeGateNativeMarkedSector N d l r k G).card:ℝ)
    rw [mul_comm A,←nsmul_eq_mul,←Finset.sum_const]
    apply Finset.sum_le_sum
    intro z hz
    have ht := degree_gate_native_sector_coefficient_bound N d D l r k G 1 h 2 w
      (by simp) hp (by norm_num) (by omega) (by omega) (hD G hG w) z hz
    rw [hw] at ht
    simpa only [A,u,q,mul_assoc] using ht
  · rw [guardedHostMean_mul]
    refine (mul_le_mul_of_nonneg_left (hCount i hi d base) hA).trans ?_
    have hClk := off_native_fixed_total_clock_exact h hp (l-k) (r-k) k
    rw [show k+(l-k)+(r-k)=u by unfold u; omega] at hClk
    have hEq : A*(offNativeFixedMarkedShapeConstant l r k*((N:ℝ)*h)*h^u)=
        B*q*((N:ℝ)*h)*(S^u/(u.factorial:ℝ)) := by
      unfold A B offNativeFixedShapeMassScale
      calc
        _ = (2*2^(1+2*u)*q*offNativeFixedMarkedShapeConstant l r k*((N:ℝ)*h))*
          (h^u*degreeGateForkMass h (l-k) (r-k) k 1) := by ring
        _ = _ := by rw [hClk]; ring
    rw [hEq]
    have hFac : (1:ℝ)≤(u.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos u
    have hPow : S^u/(u.factorial:ℝ)≤S^(1+l+(r-k)) := by
      refine (div_le_self (pow_nonneg hS₀ _) hFac).trans ?_
      rw [show 1+l+(r-k)=u+1 by unfold u; omega,pow_succ]
      exact le_mul_of_one_le_right (pow_nonneg hS₀ _) hS
    have hCap : (1:ℝ)≤(offShortReleaseOldCap L N:ℝ) := by
      exact_mod_cast (show 1≤offShortReleaseOldCap L N by unfold offShortReleaseOldCap; omega)
    have hChoose : (1:ℝ)≤((l+(r-k)).choose l:ℝ) := by
      exact_mod_cast Nat.choose_pos (show l≤l+(r-k) by omega)
    have hFee : (1:ℝ)≤72*Real.exp 2*(offShortReleaseOldCap L N:ℝ)*((l+(r-k)).choose l:ℝ) := by
      have hE : 1≤Real.exp 2 := Real.one_le_exp (by norm_num)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) hE) hCap) hChoose
    have ht := hPow.trans (le_mul_of_one_le_left (pow_nonneg hS₀ _) hFee)
    refine (mul_le_mul_of_nonneg_left ht (show 0≤B*q*((N:ℝ)*h) by
      unfold B offNativeFixedShapeMassScale offNativeFixedMarkedShapeConstant; positivity)).trans_eq ?_
    unfold offShortOldStoppedWidth
    ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
