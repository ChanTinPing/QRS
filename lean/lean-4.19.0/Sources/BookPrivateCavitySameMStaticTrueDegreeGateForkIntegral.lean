module

public import BookPrivateCavitySameMStaticTrueDegreeGateChainIntegral
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open MeasureTheory Set intervalIntegral JSP960.BookPrivateCavity
open scoped Interval
noncomputable section

def degreeGateForkMass (h : ℝ) (l r : ℕ) : ℕ→ℝ→ℝ
  | 0,t=>degreeGateChainMass h l t*degreeGateChainMass h r t
  | k+1,t=>∫ x in (0:ℝ)..t,benchmark h x^2*degreeGateForkMass h l r k x

/-- The actual shared trunk is integrated once. Its two daughters
interleave by a binomial coefficient for the arms only, not for the
trunk. This is the exact underlying scalar factor in the h² budget. -/
theorem degree_gate_shared_trunk_fork_mass (h : ℝ) (hh : 0<h) (l r k : ℕ) :
    ∀ t≥0,degreeGateForkMass h l r k t=
      ((l+r).choose l:ℝ)*degreeGateChainMass h (k+(l+r)) t := by
  induction k with
  | zero =>
    intro t ht
    rw [degreeGateForkMass,zero_add,degree_gate_chain_mass_closed h hh l t ht,
      degree_gate_chain_mass_closed h hh r t ht,degree_gate_chain_mass_closed h hh (l+r) t ht,pow_add]
    have hF (n : ℕ) : (Nat.factorial n:ℝ)≠0 := by positivity
    have hN := Nat.choose_mul_factorial_mul_factorial (show l≤l+r by omega)
    rw [show l+r-l=r by omega] at hN
    have H : ((l+r).choose l:ℝ)*(Nat.factorial l:ℝ)*(Nat.factorial r:ℝ)=
        (Nat.factorial (l+r):ℝ) := by exact_mod_cast hN
    field_simp [hF]
    linear_combination (degreeGatePriorityPrimitive h t)^l*(degreeGatePriorityPrimitive h t)^r*(-H)
  | succ k ih =>
    intro t ht
    rw [degreeGateForkMass,show k+1+(l+r)=(k+(l+r))+1 by omega,degreeGateChainMass]
    rw [←intervalIntegral.integral_const_mul]
    apply integral_congr
    intro x hx
    rw [uIcc_of_le ht] at hx
    dsimp only
    rw [ih x hx.1]
    ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
