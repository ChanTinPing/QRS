module

public import TrueFourCycleLongInjectiveActualRetainedScore
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.CodegreeMomentAssembly JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.TerminalInvariants
open scoped Classical BigOperators Topology Interval
noncomputable section

/-- The sole analytic input here is the one-orientation *per-root*
retained estimate. This theorem pays real gradients, the true
triangle denominator, the exact same H, and the original rank law.
It is not an unconditional proof of that per-root estimate. -/
theorem longInjective_native_retained_lower_from_roots
    (gain : ℝ) (hg : 0<gain)
    (good : ℕ→ℕ→Graph→Prop) (depth : ℕ→ℕ→ℕ)
    (A : ℕ→ℕ→Graph→Finset DegreeGateHostMarkedObject)
    (grad : ℕ→ℕ→Graph→Edge→ℝ)
    (hGuard : Tendsto (fun N=>prob (independentOffPrefixLaw N)
      (fun w=>decide (¬traceGood (good N) 0 (physicalCompleteGraph N) w))) atTop (𝓝 0))
    (hGate : ∀ᶠ N : ℕ in atTop,∀ i<lowerCommonSteps N,∀ G,good N i G→
      let z : TrackingState := ⟨G,i,fun _=>0,fun _=>0⟩
      i≤sharedBFLH N ∧ physicalCompleteStateOK N z ∧ longInjectiveStripe N z ∧
        longInjectiveDelta N i≤1/2 ∧ (∀ w∈A N i G,w.1∈G) ∧
        ∀ e∈G,|grad N i G e|≤(N:ℝ)^(1/2-gain))
    (hRoot : ∀ᶠ N : ℕ in atTop,∀ i<lowerCommonSteps N,∀ G,good N i G→
      ∀ b∈Icc (0:ℝ) 1,∀ e∈G,
      |∑ w∈(A N i G).filter (fun w=>w.1=e),degreeGateNativeMarkedCoefficient N (depth N i) G 1 b w|
        ≤(N:ℝ)^(-1/2+gain/2)*Real.sqrt (sharedBFLD N i))
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun N=>prob (independentOffPrefixLaw N) (fun z=>decide
      ((∑ i∈range (lowerCommonSteps N), ∫ b in (0:ℝ)..1,
        let G := offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) z
        (1-b)*offNativeRetainedDialScore N (depth N i) G (A N i G) (grad N i G) b)
        < -(ε*(N:ℝ)^(3/2:ℝ))))) atTop (𝓝 0) := by
  let budget (N : ℕ) := 12*(N:ℝ)^(-gain/2)
  have hNN (N : ℕ) : 0≤budget N := mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)
  have hLog := ((isLittleO_log_rpow_atTop (show 0<gain/2 by linarith)).tendsto_div_nhds_zero).comp
    tendsto_natCast_atTop_atTop
  have hLog' := hLog.const_mul 12
  have hLimit : Tendsto (fun N=>budget N*Real.log (N:ℝ)) atTop (𝓝 0) := by
    have heq : (fun N : ℕ=>12*(Real.log (N:ℝ)/(N:ℝ)^(gain/2))) =ᶠ[atTop]
        (fun N=>budget N*Real.log (N:ℝ)) := by
      filter_upwards [eventually_ge_atTop (12:ℕ)] with N hN
      have hN₀ : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
      dsimp only [budget]
      rw [show -gain/2= -(gain/2) by ring,Real.rpow_neg hN₀.le]
      ring
    rw [mul_zero] at hLog'
    exact hLog'.congr' heq
  apply longInjective_native_retained_harmonic_tail good depth A grad budget hNN hLimit _ hGuard ε hε
  filter_upwards [hGate,hRoot,eventually_ge_atTop (12:ℕ)] with N hg' hr' hN
  intro i hi G hG b hb
  let z : TrackingState := ⟨G,i,fun _=>0,fun _=>0⟩
  obtain ⟨hi',hz,hST,hδ,hA,hGrad⟩ := hg' i hi G hG
  have hN₀ : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  let h := sharedBFLD N i
  have hh : 0<h := by
    have hp := longInjective_density_pos hN hi'
    dsimp only [h,sharedBFLD]
    positivity
  let B := (N:ℝ)^(1/2-gain)
  let C := (N:ℝ)^(-1/2+gain/2)*Real.sqrt h
  have H := longInjective_actual_retained_score_from_roots N (depth N i) z hN hi' hz hST hδ
    (A N i G) hA (grad N i G) b B C (by unfold B;positivity) (by unfold C;positivity)
    hGrad (hr' i hi G hG b hb)
  refine H.trans_eq ?_
  change 12*B*C/h=budget N*(1/Real.sqrt h)
  unfold B C budget
  have he : (N:ℝ)^(1/2-gain)*(N:ℝ)^(-1/2+gain/2)=(N:ℝ)^(-gain/2) := by
    rw [←Real.rpow_add hN₀]
    congr 1
    ring
  rw [show 12*(N:ℝ)^(1/2-gain)*((N:ℝ)^(-1/2+gain/2)*Real.sqrt h)=
    12*((N:ℝ)^(1/2-gain)*(N:ℝ)^(-1/2+gain/2))*Real.sqrt h by ring,he]
  field_simp [hh.ne',(Real.sqrt_pos.2 hh).ne']
  rw [mul_assoc _ (Real.sqrt h) (Real.sqrt h),Real.mul_self_sqrt hh.le]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
