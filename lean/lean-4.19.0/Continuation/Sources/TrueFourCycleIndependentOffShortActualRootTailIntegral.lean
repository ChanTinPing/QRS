module

public import TrueFourCycleIndependentOffShortActualTailIntegrand
public import TrueFourCycleIndependentOffShortActualRootReadoutExact
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set MeasureTheory NormedSpace JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped BigOperators Interval
noncomputable section

set_option maxHeartbeats 500000 in
/-- This is the literal third root debt of 4d2037d4, not an
auxiliary finite tail. No interchange of infinite sums and integrals. -/
theorem off_short_actual_root_tail_sum
    (N d L J : ℕ) (G : Graph) (h ζ : ℝ) (hh : 1≤h) (hζ : 0≤ζ)
    (hSmall : ζ*degreeGateNormHorizon h≤1)
    (hClock : 2*degreeGateNormHorizon h=Real.log (1+2*h))
    (hq : 0≤degreeGateModelQ h 1)
    (hRow : let T := liveProposals (physicalCompleteOffers N) G
      let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
      ∀ e : CutEdge G, h⁻¹*(∑ τ : CutFace T,∑ j : CutEdge G,
        if e∈physicalFace G T hw τ ∧ j∈physicalFace G T hw τ ∧ j≠e
        then (1:ℝ) else 0) ≤ 2*(1+ζ)) :
    let S := degreeGateNormHorizon h
    (∑ e : CutEdge G, |offShortActualRootKernelTail N d L J G h e|)≤
      (degreeGateModelQ h 1*S*(∑ m∈range (2*L+1),
        S^m*(∑ f : CutEdge G,|offShortActualLocalField N d L G h m f|)))*
        ((2:ℝ)⁻¹^(J+1)*(9*Real.exp 4)*h^2) := by
  intro S
  let T := liveProposals (physicalCompleteOffers N) G
  let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
  let P := physicalTransition G T hw h
  let q := degreeGateModelQ h 1
  let C := (2:ℝ)⁻¹^(J+1)*(9*Real.exp 4)*h^2
  let W := ∑ m∈range (2*L+1),S^m*(∑ f : CutEdge G,|offShortActualLocalField N d L G h m f|)
  let F (u : ℝ) (f : CutEdge G) := ∑ m∈range (2*L+1),(-u)^m*offShortActualLocalField N d L G h m f
  let U (e : CutEdge G) (u : ℝ) := ∑ f : CutEdge G,(exp ((-(S-u)) • P)) (Pi.single f 1) e * F u f
  let V (e : CutEdge G) (u : ℝ) := ∑ k∈range (J+1), ((-(S-u))^k/(k.factorial:ℝ)) *
    (∑ f : CutEdge G,(P^k) (Pi.single f 1) e*F u f)
  let H (e : CutEdge G) (u : ℝ) := U e u-V e u
  let : NormedAlgebra ℚ (ResourceOp (CutEdge G)) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hS : 0≤S := (degree_gate_normal_horizon_pos h (by linarith)).le
  have hU (e : CutEdge G) : Continuous (U e) := by
    unfold U
    apply continuous_finsetSum
    intro f _
    apply Continuous.mul
    · have hc : Continuous (fun u : ℝ => exp ((-(S-u)) • P)) :=
        NormedSpace.exp_continuous.comp
          ((continuous_const.sub continuous_id).neg.smul continuous_const)
      exact (continuous_apply e).comp (hc.clm_apply (continuous_const (y:=Pi.single f 1)))
    · unfold F
      fun_prop
  have hV (e : CutEdge G) : Continuous (V e) := by unfold V F; fun_prop
  have hH (e : CutEdge G) : Continuous (H e) := (hU e).sub (hV e)
  have hD (u : ℝ) (hu : u∈Icc (0:ℝ) S) : ∑ e : CutEdge G,|H e u|≤C*W := by
    have hEq (e : CutEdge G) : H e u =
        ∑ f : CutEdge G, ((exp ((-(S-u)) • P)) (Pi.single f 1) e -
           ∑ k∈range (J+1), ((-(S-u))^k/(k.factorial:ℝ))*(P^k) (Pi.single f 1) e)*F u f := by
      unfold H U V
      simp only [sub_mul,Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum,mul_assoc]
      congr 1
      exact Finset.sum_comm
    simp only [hEq]
    exact off_short_actual_kernel_tail_integrand N d L (J+1) G h ζ u hh hζ hu.1 hu.2 hSmall hClock hRow
  have hRead (e : CutEdge G) :
      offShortActualRootKernelTail N d L J G h e = q*(∫ u in (0:ℝ)..S,H e u) := by
    rw [show (∫ u in (0:ℝ)..S,H e u) = (∫ u in (0:ℝ)..S,U e u)-(∫ u in (0:ℝ)..S,V e u) from
      intervalIntegral.integral_sub ((hU e).intervalIntegrable _ _) ((hV e).intervalIntegrable _ _)]
    unfold offShortActualRootKernelTail
    have hv : offShortActualFiniteKernelRow N d L (J+1) G h e = (∫ u in (0:ℝ)..S,V e u) := by
      unfold offShortActualFiniteKernelRow
      apply intervalIntegral.integral_congr
      intro u _
      unfold V offFreshDividedPower
      apply Finset.sum_congr rfl
      intro k _
      rw [show (-(S-u))^k=(-1:ℝ)^k*(S-u)^k by rw [←mul_pow,neg_one_mul] ]
      ring
    rw [hv]
    rfl
  have hq' : 0≤q := hq
  simp only [hRead,abs_mul,abs_of_nonneg hq',←Finset.mul_sum]
  have hAbs (e : CutEdge G) : IntervalIntegrable (fun u=>|H e u|) volume 0 S :=
    (hH e).abs.intervalIntegrable _ _
  calc
    _ ≤ q*(∑ e : CutEdge G,∫ u in (0:ℝ)..S,|H e u|) := by
      apply mul_le_mul_of_nonneg_left _ hq
      exact Finset.sum_le_sum (fun e _=>by
        simpa only [Real.norm_eq_abs] using
          (intervalIntegral.norm_integral_le_integral_norm (f:=H e) hS))
    _ = q*(∫ u in (0:ℝ)..S,∑ e : CutEdge G,|H e u|) := by
      rw [intervalIntegral.integral_finsetSum (fun e _=>hAbs e)]
    _ ≤ q*(∫ _u in (0:ℝ)..S,C*W) := by
      apply mul_le_mul_of_nonneg_left _ hq
      exact intervalIntegral.integral_mono_on hS
        ((continuous_finsetSum _ fun e _ => (hH e).abs).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) hD
    _ = _ := by simp [C,W]; ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
