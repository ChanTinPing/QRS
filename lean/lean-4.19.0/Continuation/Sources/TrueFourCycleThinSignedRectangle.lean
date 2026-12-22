module

public import TrueFourCycleIndependentOffFreshNativeLongHomogeneous
public import TrueFourCycleIndependentOffNativeTrueLongRootForkSignedClockEnvelope
public import TrueFourCycleThinPositiveForkClock
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set MeasureTheory
open scoped Classical BigOperators Interval
noncomputable section

def offThinSignedForkTerm (S : ℝ) (k a b : ℕ) : ℝ :=
  (-((-2:ℝ)^k)) * (-1:ℝ)^(a+b) * ((a+b).choose a:ℝ) *
    offFreshDividedPower (k+a+b+1) S

def offThinSignedForkCube (S : ℝ) (K A : ℕ) : ℝ :=
  ∑ k∈range K,∑ a∈range A,∑ b∈range A,offThinSignedForkTerm S k a b

private theorem off_thin_clock_arm_product (a b : ℕ) (s : ℝ) :
    offNativeSignedArm s a*offNativeSignedArm s b =
      (-1:ℝ)^(a+b)*((a+b).choose a:ℝ)*offFreshDividedPower (a+b) s := by
  have h := off_native_root_signed_arm_pair (a+b) a (Nat.le_add_right a b) s
  rw [Nat.add_sub_cancel_left] at h
  rw [h]
  unfold offFreshDividedPower
  rw [show -s=(-1:ℝ)*s by ring,mul_pow]
  ring

theorem off_thin_signed_fork_cube_integral (S : ℝ) (hS : 0≤S) (K L : ℕ) :
    offThinSignedForkCube S K (L+1)=
      ∫ u in (0:ℝ)..S,(-offFreshArmTaylor K (S-u))*(offNativeSignedShortArmPoly L u)^2 := by
  let f (k a b : ℕ) (u : ℝ) := (-((-2:ℝ)^k))*offFreshDividedPower k (S-u)*
    (offNativeSignedArm u a*offNativeSignedArm u b)
  have hF (k a b : ℕ) : Continuous (f k a b) := by
    unfold f offFreshDividedPower offNativeSignedArm
    fun_prop
  have hEq (u : ℝ) :
      ∑ k∈range K,∑ a∈range (L+1),∑ b∈range (L+1),f k a b u =
        (-offFreshArmTaylor K (S-u))*(offNativeSignedShortArmPoly L u)^2 := by
    let c (k : ℕ) := (-((-2:ℝ)^k))*offFreshDividedPower k (S-u)
    have hTrunk : (∑ k∈range K,c k)=-offFreshArmTaylor K (S-u) := by
      unfold offFreshArmTaylor
      rw [←Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun k _=>?_)
      unfold c offFreshDividedPower
      rw [mul_pow]
      ring
    have hArms :
        (∑ a∈range (L+1),∑ b∈range (L+1),offNativeSignedArm u a*offNativeSignedArm u b)=
          (offNativeSignedShortArmPoly L u)^2 := by
      unfold offNativeSignedShortArmPoly
      rw [pow_two,Finset.sum_mul]
      simp only [Finset.mul_sum]
    rw [←hTrunk,←hArms,Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _=>?_)
    simp only [Finset.mul_sum,f,c]
  simp_rw [←hEq]
  rw [intervalIntegral.integral_finsetSum (fun k _=>
    (continuous_finsetSum _ (fun a _=>continuous_finsetSum _ (fun b _=>hF k a b))).intervalIntegrable _ _)]
  unfold offThinSignedForkCube
  apply Finset.sum_congr rfl
  intro k _
  rw [intervalIntegral.integral_finsetSum (fun a _=>
    (continuous_finsetSum _ (fun b _=>hF k a b)).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro a _
  rw [intervalIntegral.integral_finsetSum (fun b _=>(hF k a b).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro b _
  have hTerm (u : ℝ) : f k a b u =
      ((-((-2:ℝ)^k)) * (-1:ℝ)^(a+b)*((a+b).choose a:ℝ)) *
        (offFreshDividedPower k (S-u)*offFreshDividedPower (a+b) u) := by
    unfold f
    rw [off_thin_clock_arm_product]
    ring
  simp_rw [hTerm]
  rw [intervalIntegral.integral_const_mul,off_fresh_divided_power_convolution S hS]
  unfold offThinSignedForkTerm
  rw [show k+(a+b)+1=k+a+b+1 by omega]

/-- Subtract the actual short-arm rectangle from the common positive
history, before the sign norm. This is the completed box used to
bound the retained triangular-cut signed sum. -/
theorem off_thin_signed_fork_cube_diff_bound (S : ℝ) (hS : 0≤S) (K J L : ℕ) :
    let E := ((2:ℝ)^K)⁻¹*Real.exp (4*S)
    let D := ((2:ℝ)^(J+1))⁻¹*Real.exp (2*S)
    |offThinSignedForkCube S K (J+1)-offThinSignedForkCube S K (L+1)| ≤
      S*(1+E)*((1+D)^2+((L+1:ℕ):ℝ)^2*(1+S)^(2*L)) := by
  intro E D
  let F (u : ℝ) := (-offFreshArmTaylor K (S-u))*
    ((offNativeSignedShortArmPoly J u)^2-(offNativeSignedShortArmPoly L u)^2)
  have hTaylor (j : ℕ) : Continuous (offNativeSignedShortArmPoly j) := by
    unfold offNativeSignedShortArmPoly offNativeSignedArm
    exact continuous_finsetSum _ (fun a _=>by fun_prop)
  have hA : Continuous (fun u : ℝ=> -offFreshArmTaylor K (S-u)) :=
    ((off_fresh_arm_taylor_continuous K).comp (continuous_const.sub continuous_id)).neg
  have hF : Continuous F := hA.mul (((hTaylor J).pow 2).sub ((hTaylor L).pow 2))
  have hInt (j : ℕ) : IntervalIntegrable
      (fun u => -offFreshArmTaylor K (S-u) * (offNativeSignedShortArmPoly j u)^2) volume 0 S :=
    (hA.mul ((hTaylor j).pow 2)).intervalIntegrable _ _
  rw [off_thin_signed_fork_cube_integral S hS K J,
    off_thin_signed_fork_cube_integral S hS K L,
    ←intervalIntegral.integral_sub (hInt J) (hInt L)]
  change |∫ u in (0:ℝ)..S,
    -offFreshArmTaylor K (S-u) * (offNativeSignedShortArmPoly J u)^2 -
      -offFreshArmTaylor K (S-u) * (offNativeSignedShortArmPoly L u)^2| ≤ _
  simp_rw [←mul_sub]
  apply (intervalIntegral.abs_integral_le_integral_abs hS).trans
  have hPoint (u : ℝ) (hu : u∈Icc 0 S) : |F u|≤
      (1+E)*((1+D)^2+((L+1:ℕ):ℝ)^2*(1+S)^(2*L)) := by
    have hCut := off_long_root_signed_partial_exp_tail K (-2*(S-u))
    have hTrunk : |offFreshArmTaylor K (S-u)|≤1+E := by
      have hTail : |offFreshArmTaylor K (S-u)-Real.exp (-2*(S-u))|≤E := by
        rw [abs_sub_comm,offFreshArmTaylor]
        refine hCut.trans ?_
        dsimp [E]
        rw [abs_of_nonpos (show -2*(S-u)≤0 by linarith only [hu.2])]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith only [hu.1])) (by positivity)
      have hExp : |Real.exp (-2*(S-u))|≤1 := by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (by linarith only [hu.2])
      have H := abs_add_le (offFreshArmTaylor K (S-u)-Real.exp (-2*(S-u))) (Real.exp (-2*(S-u)))
      rw [sub_add_cancel] at H
      linarith only [H,hTail,hExp]
    have hTaylorJ : |offNativeSignedShortArmPoly J u|≤1+D := by
      have hTail : |offNativeSignedShortArmPoly J u-Real.exp (-u)|≤D := by
        rw [abs_sub_comm]
        unfold offNativeSignedShortArmPoly offNativeSignedArm
        refine (off_long_root_signed_partial_exp_tail (J+1) (-u)).trans ?_
        dsimp [D]
        rw [abs_neg,abs_of_nonneg hu.1]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 (by norm_num))) (by positivity)
      have hExp : |Real.exp (-u)|≤1 := by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (by linarith only [hu.1])
      have H := abs_add_le (offNativeSignedShortArmPoly J u-Real.exp (-u)) (Real.exp (-u))
      rw [sub_add_cancel] at H
      linarith only [H,hTail,hExp]
    have hSquareJ : |(offNativeSignedShortArmPoly J u)^2|≤(1+D)^2 := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hTaylorJ _
    have hSquareL : |(offNativeSignedShortArmPoly L u)^2|≤
        ((L+1:ℕ):ℝ)^2*(1+S)^(2*L) := by
      rw [abs_pow]
      calc
        _ ≤ (((L+1:ℕ):ℝ)*(1+u)^L)^2 :=
          pow_le_pow_left₀ (abs_nonneg _) (off_long_root_signed_short_poly_bound L u hu.1) _
        _ ≤ (((L+1:ℕ):ℝ)*(1+S)^L)^2 := by
          have hu₀ : 0≤u := hu.1
          exact pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (add_le_add_right hu.2 1) L) (by positivity)) 2
        _ = _ := by rw [mul_pow,←pow_mul]; congr 2; omega
    have hArms := (abs_sub _ _).trans (add_le_add hSquareJ hSquareL)
    unfold F
    rw [abs_mul,abs_neg]
    exact mul_le_mul hTrunk hArms (abs_nonneg _) (by unfold E; positivity)
  refine (intervalIntegral.integral_mono_on hS (hF.abs.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) hPoint).trans_eq ?_
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
