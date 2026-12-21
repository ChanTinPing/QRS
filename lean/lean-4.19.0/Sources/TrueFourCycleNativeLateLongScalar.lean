module

public import TrueFourCycleNativeLateExteriorScalarSlack
public import TrueFourCycleNativeLateGlobalSeries
@[expose] public section

/-! The named, ordinary-prefix and ordinary-suffix inventories
are combined before bounding the handoff loss. In particular
the named plan's 23 choices do not multiply the price of each
ordinary birth. -/
namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut Filter
open scoped BigOperators Topology
noncomputable section

set_option maxHeartbeats 9500000 in
theorem late_long_cone_three_length_normalization
    {N p D row R : ℝ} (hN : 0≤N) (hp : 0≤p) (hD : 1024≤D)
    (hRow : 0≤row) (hRow' : row≤3*D) (hR : 1≤R) (hLive : N*p^2≤2*D)
    (A B S E ell : ℕ) (paid : ℕ→ℕ→ℕ→ℕ)
    (hPaid : ∀ a b s,paid a b s≤a+b+s ∧ a+b+s-paid a b s≤ell) :
    let α := paidWindowMass D 1
    let C : ℝ := 3*27^3*464
    (∑ a∈Finset.range A,∑ b∈Finset.range B,∑ s∈Finset.range S,
      (R+(a:ℝ)+(b:ℝ)+(s:ℝ))^E*(23:ℝ)^a*(27^3:ℝ)^b*(464:ℝ)^(a+b+s)*
      N^(a+b+1)*p^(7+2*(a+b))*(3*row)^s*
      (α^(paid a b s)/((paid a b s).factorial:ℝ))) ≤
      (2*D)*(p^5*(2*D)^ell*(R^(E+ell)*((E+ell).factorial:ℝ)*Real.exp 1)^3*
        Real.exp ((7/2)*Real.exp 1*C*Real.log (1+2*D))) := by
  intro α C
  have hα : 0≤α := (paid_window_small_on_unit hD (by norm_num : (1:ℝ)∈Set.Icc 0 1)).1
  have hCut : 0≤2*D := by linarith
  have hPrice (a b s : ℕ) :
      (R+(a:ℝ)+(b:ℝ)+(s:ℝ))^E*(23:ℝ)^a*(27^3:ℝ)^b*(464:ℝ)^(a+b+s)*
      N^(a+b+1)*p^(7+2*(a+b))*(3*row)^s*(α^(paid a b s)/((paid a b s).factorial:ℝ)) ≤
      (2*D)*((R+(a:ℝ)+(b:ℝ)+(s:ℝ))^E*C^(a+b+s)*N^(a+b)*p^(5+2*(a+b))*(3*D)^s*
        (α^(paid a b s)/((paid a b s).factorial:ℝ))) := by
    let U := (R+(a:ℝ)+(b:ℝ)+(s:ℝ))^E * (α^(paid a b s)/((paid a b s).factorial:ℝ))
    let lab := N^(a+b)*p^(5+2*(a+b))
    let C₀ : ℝ := 27^3
    have hU : 0≤U := by unfold U; positivity
    have hLab : 0≤lab := by unfold lab; positivity
    have h₀ : 0≤(3*row)^s := by positivity
    have h₁ : (3*row)^s≤(3*(3*D))^s := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h₂ : (23:ℝ)^a≤C₀^a := pow_le_pow_left₀ (by norm_num) (by norm_num [C₀]) _
    have h₃ : (3:ℝ)^s≤C₀^s := pow_le_pow_left₀ (by norm_num) (by norm_num [C₀]) _
    have hBase : 0≤C₀ := by positivity
    have hm₁ := mul_le_mul_of_nonneg_right h₂ (pow_nonneg hBase b)
    have hm₂ := mul_le_mul hm₁ h₁ h₀ (mul_nonneg (pow_nonneg hBase a) (pow_nonneg hBase b))
    have hm₃ : (23:ℝ)^a*C₀^b*(3*row)^s≤(3*C₀)^(a+b+s)*(3*D)^s := by
      apply hm₂.trans
      have hf : (3* (3*D))^s=(3:ℝ)^s*(3*D)^s := mul_pow _ _ _
      rw [hf,show C₀^a*C₀^b*((3:ℝ)^s*(3*D)^s)=C₀^(a+b)*(3:ℝ)^s*(3*D)^s by
        rw [pow_add]; ring]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc
        _ ≤ C₀^(a+b)*C₀^s := mul_le_mul_of_nonneg_left h₃ (by positivity)
        _ = C₀^(a+b+s) := (pow_add C₀ _ _).symm
        _ ≤ _ := pow_le_pow_left₀ hBase (by linarith) _
    calc
      _ = U*(lab*(N*p^2)*((464:ℝ)^(a+b+s)*((23:ℝ)^a*C₀^b*(3*row)^s))) := by
        unfold U lab C₀
        rw [pow_add N,pow_one,show 7+2*(a+b)=(5+2*(a+b))+2 by omega,pow_add p]
        ring
      _ ≤ U*(lab*(2*D)*((464:ℝ)^(a+b+s)*((3*C₀)^(a+b+s)*(3*D)^s))) := by
        apply mul_le_mul_of_nonneg_left _ hU
        exact mul_le_mul (mul_le_mul_of_nonneg_left hLive hLab)
          (mul_le_mul_of_nonneg_left hm₃ (by positivity))
          (by positivity) (by positivity)
      _ = _ := by
        rw [show C=(464:ℝ)*(3*C₀) by unfold C C₀; ring,mul_pow (464:ℝ) (3*C₀)]
        unfold U lab
        ring
  have hSum := Finset.sum_le_sum (s:=Finset.range A) (fun a _=>Finset.sum_le_sum (s:=Finset.range B)
    (fun b _=>Finset.sum_le_sum (s:=Finset.range S) (fun s _=>hPrice a b s)))
  simp only [←Finset.mul_sum] at hSum
  exact hSum.trans (mul_le_mul_of_nonneg_left
    (late_actual_mixed_bounded_missing_payments hN hp hD (show 0≤C by positivity)
      hR hLive A B S E ell paid hPaid) hCut)

end
end JSP960.TrueFourCycle

