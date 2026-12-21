module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkRootFibre
public import TrueFourCycleIndependentOffNativeTrueLongRootForkCollisionPay
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants
open scoped Classical BigOperators
noncomputable section

/-- The actual closed-wheel count is normalized by precisely the arm
power h^(l+r). Cancellation of the short rectangle is applied before
absolute values, and only the relative errors use unsigned pricing. -/
theorem off_long_root_actual_one_fibre_signed_sum
    (N J L x s : ℕ) (G : Graph) (h Q μ η : ℝ) (hh : 0<h)
    (hQ : 0≤Q) (hJL : 2*L≤J)
    (hCount : ∀ p∈offNativeRootForkLongLengths J L,
      |((offLongRootOrientedFibre N p.1 p.2 G x s).card:ℝ)/h^(p.1+p.2)-μ|≤η*μ) :
    let S := Real.log (1+2*h)/2
    |(∑ p∈offNativeRootForkLongLengths J L, Q*((-1:ℝ)^(p.1+p.2)*
      degreeGateForkMass h p.1 p.2 0 1)*((offLongRootOrientedFibre N p.1 p.2 G x s).card:ℝ)) -
      Q*μ*((∑ u∈range (J+1),(-2*S)^u/(u.factorial:ℝ))-(offNativeSignedShortArmPoly L S)^2)| ≤
      ∑ p∈offNativeRootForkLongLengths J L,
        Q*(η*μ) * |offNativeSignedArm S p.1*offNativeSignedArm S p.2| := by
  intro S
  let R := offNativeRootForkLongLengths J L
  let W (p : ℕ×ℕ) := offNativeSignedArm S p.1*offNativeSignedArm S p.2
  let n (p : ℕ×ℕ) := ((offLongRootOrientedFibre N p.1 p.2 G x s).card:ℝ)/h^(p.1+p.2)
  have hW : (∑ p∈R,W p)=_ := off_native_true_long_root_signed_clock J L hJL S
  have hTerm (p : ℕ×ℕ) :
      Q*((-1:ℝ)^(p.1+p.2)*degreeGateForkMass h p.1 p.2 0 1)*
        ((offLongRootOrientedFibre N p.1 p.2 G x s).card:ℝ) = Q*W p*n p := by
    rw [show W p = h^(p.1+p.2)*((-1:ℝ)^(p.1+p.2)*degreeGateForkMass h p.1 p.2 0 1)
        from (off_native_true_root_fork_mass_scaled h hh p.1 p.2).symm]
    dsimp [n]
    field_simp [hh.ne']
    ring
  rw [←hW,Finset.mul_sum,←Finset.sum_sub_distrib]
  simp only [hTerm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro p hp
  rw [show Q*W p*n p-Q*μ*W p=Q*(n p-μ)*W p by ring,abs_mul,abs_mul,abs_of_nonneg hQ]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCount p hp) hQ) (abs_nonneg _)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
