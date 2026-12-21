module

public import TrueFourCycleLongInjectivePhaseForkAtom
public import BookPrivateCavitySameMStaticTrueDegreeGateInitialAtZero
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open MeasureTheory Set JSP960.TrueFourCycle JSP960.BookPrivateCavity
open scoped BigOperators
noncomputable section

/-- Exactly (h^{k+1+a+b}) rescales the genuine shared-trunk
fork mass. The additional (h) from the closing choice belongs
to the geometry, not to the time integral. -/
theorem longInjective_phase_literal_fork (h : ℝ) (hh : 0<h) (k a b : ℕ) :
    h^(k+1+a+b)*degreeGateForkMass h a b (k+1) 1 =
      ((a+b).choose a:ℝ)*longInjectivePhaseTerm (k+(a+b)+1) (degreeGateNormHorizon h) := by
  rw [degree_gate_shared_trunk_fork_mass h hh a b (k+1) 1 (by norm_num),
    degree_gate_chain_mass_closed h hh _ 1 (by norm_num)]
  have hS : degreeGateNormHorizon h=h*degreeGatePriorityPrimitive h 1 := by
    unfold degreeGateNormHorizon degreeGatePriorityPrimitive
    field_simp [hh.ne']
    ring_nf
  rw [hS,longInjectivePhaseTerm,mul_pow]
  rw [show k+1+(a+b)=k+(a+b)+1 by omega,show k+1+a+b=k+(a+b)+1 by omega]
  ring

theorem longInjective_phase_literal_signed_fork (h : ℝ) (hh : 0<h) (k a b : ℕ) :
    (-1:ℝ)^(k+1+a+b)*2^k*h^(k+1+a+b)*degreeGateForkMass h a b (k+1) 1 =
      -(∫ u in (0:ℝ)..degreeGateNormHorizon h,
        ((-2:ℝ)^k*longInjectivePhaseTerm k (degreeGateNormHorizon h-u))*
        (longInjectivePhaseTerm a (-u)*longInjectivePhaseTerm b (-u))) := by
  rw [mul_assoc,longInjective_phase_literal_fork h hh k a b,←mul_assoc]
  exact longInjective_phase_shared_fork_atom _ k a b

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
