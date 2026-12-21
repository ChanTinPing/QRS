module

public import TrueFourCycleIndependentOffActualMiddleGuard
public import BookPrivateCavitySameMStaticTrueDegreeGateHostNativeCoeffMean
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- For fixed total positive length, keep the divided power. The
summed exp(4S) estimate would lose two widths even for this bin. -/
theorem off_native_fixed_total_clock_exact (h : ℝ) (hh : 0<h) (l r k : ℕ) :
    h^(k+l+r)*degreeGateForkMass h l r k 1 =
      ((l+r).choose l:ℝ)*(degreeGateNormHorizon h)^(k+l+r)/(Nat.factorial (k+l+r):ℝ) := by
  rw [degree_gate_shared_trunk_fork_mass h hh l r k 1 (by norm_num)]
  have hLen : k+(l+r)=k+l+r := by omega
  rw [hLen]
  rw [show h^(k+l+r)*(((l+r).choose l:ℝ)*degreeGateChainMass h (k+l+r) 1)=
    ((l+r).choose l:ℝ)*(h^(k+l+r)*degreeGateChainMass h (k+l+r) 1) by ring,
    degree_gate_chain_normalized_one h hh]
  ring

theorem off_native_fixed_total_cancel_width (h L : ℝ) (hh : 0<h)
    (hL0 : 0≤L) (hL : L≤2*h) (l r k : ℕ) :
    L^(k+l+r)*degreeGateForkMass h l r k 1 ≤
      (2:ℝ)^(k+l+r)*(((l+r).choose l:ℝ)*
       (degreeGateNormHorizon h)^(k+l+r)/(Nat.factorial (k+l+r):ℝ)) := by
  have hC := degree_gate_fork_mass_pos h hh l r k
  calc
    _ ≤ (2*h)^(k+l+r)*degreeGateForkMass h l r k 1 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL0 hL _) hC
    _ = _ := by
      rw [mul_pow,mul_assoc,off_native_fixed_total_clock_exact h hh]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
