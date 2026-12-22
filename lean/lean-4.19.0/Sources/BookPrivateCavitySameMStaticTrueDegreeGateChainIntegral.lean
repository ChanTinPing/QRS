module

public import BookPrivateCavityStability
public import BookPrivateCavitySameMStaticTrueDegreeGateTemporalBudget
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open MeasureTheory Set intervalIntegral JSP960.BookPrivateCavity
open scoped Interval
noncomputable section

def degreeGatePriorityPrimitive (h t : ℝ) : ℝ := Real.log (1+2*h*t)/(2*h)

theorem degree_gate_priority_primitive_deriv (h t : ℝ) (hh : 0<h) (ht : 0≤t) :
    HasDerivAt (degreeGatePriorityPrimitive h) ((benchmark h t)^2) t := by
  have hAff := ((hasDerivAt_id t).const_mul (2*h)).const_add 1
  have hArg : 0<1+2*h*t := by positivity
  have hD := (hAff.log (by simpa only [id_eq] using hArg.ne')).div_const (2*h)
  rw [benchmark_sq hh.le ht]
  convert hD using 1
  · rfl
  · simp only [id_eq]
    field_simp [hArg.ne',hh.ne']

def degreeGateChainMass (h : ℝ) : ℕ→ℝ→ℝ
  | 0,_=>1
  | k+1,t=>∫ x in (0:ℝ)..t,benchmark h x^2*degreeGateChainMass h k x

/-- The whole strictly ordered positive-time chain has the usual
factorial volume in the logarithmic priority coordinate, with the
correct field-scale factor h⁻ᵏ. -/
theorem degree_gate_chain_mass_closed (h : ℝ) (hh : 0<h) (k : ℕ) :
    ∀ t≥0,degreeGateChainMass h k t=
      (degreeGatePriorityPrimitive h t)^k/(Nat.factorial k:ℝ) := by
  induction k with
  | zero => intro t _; simp [degreeGateChainMass]
  | succ k ih =>
    intro t ht
    rw [degreeGateChainMass]
    have hCong : (∫ x in (0:ℝ)..t,benchmark h x^2*degreeGateChainMass h k x)=
        ∫ x in (0:ℝ)..t,benchmark h x^2*((degreeGatePriorityPrimitive h x)^k/(Nat.factorial k:ℝ)) := by
      apply integral_congr
      intro x hx
      rw [Set.uIcc_of_le ht] at hx
      change benchmark h x^2*degreeGateChainMass h k x=benchmark h x^2*((degreeGatePriorityPrimitive h x)^k/(Nat.factorial k:ℝ))
      rw [ih x hx.1]
    rw [hCong]
    let H (x : ℝ) := (degreeGatePriorityPrimitive h x)^(k+1)/(Nat.factorial (k+1):ℝ)
    have hD (x : ℝ) (hx : 0≤x) :
        HasDerivAt H (benchmark h x^2*((degreeGatePriorityPrimitive h x)^k/(Nat.factorial k:ℝ))) x := by
      have h' := ((degree_gate_priority_primitive_deriv h x hh hx).pow (k+1)).div_const
        (Nat.factorial (k+1):ℝ)
      convert h' using 1
      rw [Nat.factorial_succ,Nat.cast_mul,show k+1-1=k by omega]
      have hK : ((k+1:ℕ):ℝ)≠0 := by positivity
      have hf : (Nat.factorial k:ℝ)≠0 := by exact_mod_cast (Nat.factorial_pos k).ne'
      field_simp [hK,hf]

    have hCont : ContinuousOn
        (fun x=>benchmark h x^2*((degreeGatePriorityPrimitive h x)^k/(Nat.factorial k:ℝ))) (Icc 0 t) := by
      intro x hx
      have hP := (degree_gate_priority_primitive_deriv h x hh hx.1).continuousAt
      have hA : 0<1+2*h*x := by have hx0:=hx.1; positivity
      have hAffine : ContinuousAt (fun y : ℝ=>1+2*h*y) x := by fun_prop
      have hInv := hAffine.inv₀ hA.ne'
      have hW : ContinuousOn (fun y=>benchmark h y^2) (Icc 0 t) := by
        apply ContinuousOn.congr (f:=fun y =>(1+2*h*y)⁻¹)
        · intro y hy
          have hQ : 0<1+2*h*y := by have hY:=hy.1; positivity
          exact ((show ContinuousAt (fun y : ℝ=>1+2*h*y) y by fun_prop).inv₀ hQ.ne').continuousWithinAt
        · intro y hy
          exact benchmark_sq hh.le hy.1
      exact (hW x hx).mul ((hP.continuousWithinAt.pow k).div_const _)
    have hI : IntervalIntegrable
        (fun x=>benchmark h x^2*((degreeGatePriorityPrimitive h x)^k/(Nat.factorial k:ℝ))) volume 0 t := by
      apply ContinuousOn.intervalIntegrable
      rwa [Set.uIcc_of_le ht]
    rw [integral_eq_sub_of_hasDerivAt_of_le ht
      (fun x hx=>(hD x hx.1).continuousAt.continuousWithinAt)
      (fun x hx=>hD x hx.1.le) hI]
    have h0 : H 0=0 := by simp [H,degreeGatePriorityPrimitive]
    rw [h0,sub_zero]
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
