module

public import TrueFourCycleNativeLateLongScalar
@[expose] public section

/-! At the actual shared handoff exponent there is room for the
long named sector's prefix and chamber entropy, including the
unpaid bounded seam. The constants are fixed before the limit. -/
namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut Filter
open scoped BigOperators Topology
noncomputable section

set_option maxHeartbeats 9700000 in
theorem eventually_canonical_late_long_sector_scalar
    (K R : ℝ) (hK : 0≤K) (hR : 1≤R) (E ell : ℕ)
    (hE : 1≤E) (hEll : ell≤600) :
    ∀ᶠ n : ℕ in atTop,∀ p : ℝ,0≤p → (n:ℝ)*p^2≤2*lowerCommonD n →
    ∀ A B S : ℕ,∀ row : ℝ,0≤row → row≤3*lowerCommonD n→1024≤lowerCommonD n→
    ∀ paid : ℕ→ℕ→ℕ→ℕ,
      (∀ a b s,paid a b s≤a+b+s ∧ a+b+s-paid a b s≤ell) →
    let α := paidWindowMass (lowerCommonD n) 1
    K*(∑ a∈Finset.range A,∑ b∈Finset.range B,∑ s∈Finset.range S,
      (R+(a:ℝ)+(b:ℝ)+(s:ℝ))^E*(23:ℝ)^a*(27^3:ℝ)^b*(464:ℝ)^(a+b+s)*
      (n:ℝ)^(a+b+1)*p^(7+2*(a+b))*(3*row)^s*
      (α^(paid a b s)/((paid a b s).factorial:ℝ))) ≤ (n:ℝ)^(-9/4:ℝ) := by
  let C : ℝ := 3*27^3*464
  have hC : 0≤C := by unfold C; positivity
  have hMargin : (-5:ℝ)/2+sharedCutEta*(5+2*((ell+1:ℕ):ℝ)+22*C)<(-9:ℝ)/4 := by
    have h := sharedCutEta_lower_admissible.1.le
    have hL : ((ell+1:ℕ):ℝ)≤601 := by exact_mod_cast (show ell+1≤601 by omega)
    calc
      _ ≤ (-5:ℝ)/2+sharedCutEta*(5+2*601+22*C) := by gcongr
      _ < _ := by norm_num [sharedCutEta,C]
  filter_upwards [eventually_native_late_chart_scalar_with_slack K C R (-9/4) hK hC hR
    (E-1) (ell+1) hMargin] with n hLimit
  intro p hp hLive A B S row hRow hRow' hD paid hPaid α
  have h := late_long_cone_three_length_normalization (Nat.cast_nonneg (α:=ℝ) n)
    hp hD hRow hRow' hR hLive A B S E ell paid hPaid
  let D := lowerCommonD n
  have hNe : E-1+(ell+1)=E+ell := by omega
  refine (mul_le_mul_of_nonneg_left h hK).trans ?_
  have hEq : K*(2*D*(p^5*(2*D)^ell*(R^(E+ell)*((E+ell).factorial:ℝ)*Real.exp 1)^3*
        Real.exp ((7/2)*Real.exp 1*C*Real.log (1+2*D)))) =
      K*(p^5*(2*D)^(ell+1)*(R^(E-1+(ell+1))*((E-1+(ell+1)).factorial:ℝ)*Real.exp 1)^3*
        Real.exp ((7/2)*Real.exp 1*C*Real.log (1+2*D))) := by
    rw [hNe,pow_succ (2*D) ell]
    ring
  change _ ≤ (n:ℝ)^(-9/4:ℝ)
  rw [hEq]
  exact hLimit p hp hLive

end
end JSP960.TrueFourCycle

