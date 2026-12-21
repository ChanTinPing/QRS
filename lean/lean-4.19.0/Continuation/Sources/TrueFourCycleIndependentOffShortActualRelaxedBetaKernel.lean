module

public import TrueFourCycleIndependentOffShortActualBetaFork
public import TrueFourCycleIndependentOffShortActualRelaxedPortPowerSum
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Interval
noncomputable section

/-- Equality of the literal relaxed port price and its contribution to
the negative finite kernel in 03c5d35c, on exactly the same host and
same original root. The minus sign is the shared positive birth. -/
theorem off_short_actual_relaxed_port_beta_kernel
    (N d a b J : ℕ) (G : Graph) (e : CutEdge G)
    (p : degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G)
    (h : ℝ) (hh : 0<h) :
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ τ∈T,Eligible G τ := fun _ h=>(mem_filter.mp h).2
    let f := offShortActualLocalPivot N d a b G p
    let S := degreeGateNormHorizon h
    let q := degreeGateModelQ h 1
    (∑ W∈offShortActualPortWordsAtRoot N d a b J G e p,
      offShortActualPortLeadingWeight (G:=G) (T:=T) h a b W) =
    -q*(∫ u in (0:ℝ)..S,∑ k∈range (J+1),
      ((physicalTransition G T hw h)^k) (Pi.single f 1) e *
        ((-1:ℝ)^k*offFreshDividedPower k (S-u)) *
        (h⁻¹^(a+b+1)*(-1:ℝ)^(a+b)*((a+b).choose a:ℝ)*offFreshDividedPower (a+b) u)) := by
  intro T hw f S q
  rw [off_short_actual_relaxed_port_power_sum N d a b J G e p h hh]
  rw [intervalIntegral.integral_finset_sum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    let P := ((physicalTransition G T hw h)^k) (Pi.single f 1) e
    have hβ := off_short_actual_beta_fork_factor h hh a b k
    dsimp only at hβ
    let c := P*((-1:ℝ)^k)*(h⁻¹^(a+b+1)*(-1:ℝ)^(a+b)*((a+b).choose a:ℝ))
    have hIntegrand (u : ℝ) :
        P*((-1:ℝ)^k*offFreshDividedPower k (S-u))*
          (h⁻¹^(a+b+1)*(-1:ℝ)^(a+b)*((a+b).choose a:ℝ)*offFreshDividedPower (a+b) u) =
        c*((S-u)^k/(k.factorial:ℝ)*(u^(a+b)/((a+b).factorial:ℝ))) := by
      unfold c offFreshDividedPower
      ring
    change (h^k*P)*((-1:ℝ)^(k+1+a+b)*q*degreeGateForkMass h a b (k+1) 1)=_
    rw [intervalIntegral.integral_congr (fun u _ => hIntegrand u), intervalIntegral.integral_const_mul]
    rw [show k+1+a+b=k+(a+b)+1 by omega,pow_succ,pow_add]
    calc
      _ = -q*P*((-1:ℝ)^k*(-1:ℝ)^(a+b))*
          (h^k*degreeGateForkMass h a b (k+1) 1) := by ring
      _ = _ := by rw [hβ]; unfold c; ring
  · intro k _
    apply Continuous.intervalIntegrable
    unfold offFreshDividedPower
    fun_prop

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
