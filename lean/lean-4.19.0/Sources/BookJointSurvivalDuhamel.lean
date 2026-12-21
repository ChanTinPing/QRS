module

public import BookJointSurvivalRows
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
@[expose] public section

/-!
The Duhamel inequality gives exactly the exp(P S ε) semigroup loss.
This is a propagation estimate, assuming the unmodified bound and the
Duhamel inequality for the operator pair under examination.
-/

namespace JSP960.BookJointSurvival
open MeasureTheory Set

theorem scalar_duhamel_gronwall {f : ℝ → ℝ} (hf : Continuous f)
    {P K S : ℝ} (hK : 0 ≤ K)
    (hBound : ∀ t ∈ Icc 0 S, f t ≤ P + K * (∫ x in (0 : ℝ)..t, f x)) :
    ∀ t ∈ Icc 0 S, f t ≤ P * Real.exp (K*t) := by
  let G : ℝ → ℝ := fun t => P + K * (∫ x in (0 : ℝ)..t, f x)
  let F : ℝ → ℝ := fun t => Real.exp (-(K*t)) * G t
  have hGD (t : ℝ) : HasDerivAt G (K*f t) t := by
    have hI : HasDerivAt (fun u => ∫ x in (0 : ℝ)..u, f x) (f t) t :=
      intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
        (hf.stronglyMeasurableAtFilter volume _) hf.continuousAt
    exact (hI.const_mul K).const_add P
  have hFD (t : ℝ) :
      HasDerivAt F (Real.exp (-(K*t))*K*(f t - G t)) t := by
    have hE := (((hasDerivAt_id t).const_mul K).neg).exp
    convert hE.mul (hGD t) using 1
    · rfl
    · simp
      ring
  have hAnti : AntitoneOn F (Icc 0 S) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (continuous_iff_continuousAt.mpr (fun x => (hFD x).continuousAt)).continuousOn
      (fun x _ => (hFD x).hasDerivWithinAt)
    intro x hx
    have hD : f x ≤ G x := hBound x (interior_subset hx)
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (Real.exp_pos _).le hK) (sub_nonpos.mpr hD)
  intro t ht
  have h₀ : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl,ht.1.trans ht.2⟩
  have hF := hAnti h₀ ht ht.1
  have hF0 : F 0 = P := by simp [F,G]
  rw [hF0] at hF
  have hG : G t ≤ Real.exp (K*t)*P := by
    change Real.exp (-(K*t))*G t ≤ P at hF
    rwa [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at hF
  exact (hBound t ht).trans (by simpa [G,mul_comm] using hG)

/-- Uniform envelope for a disabled list whose normalized linear
operator perturbation has size ε = 2d0/h. -/
theorem bounded_disabled_semigroup {f : ℝ → ℝ} (hf : Continuous f)
    {P ε S : ℝ} (hP : 0 ≤ P) (hε : 0 ≤ ε)
    (hBound : ∀ t ∈ Icc 0 S, f t ≤ P + (P*ε) * (∫ x in (0 : ℝ)..t, f x)) :
    ∀ t ∈ Icc 0 S, f t ≤ P * Real.exp (P*S*ε) := by
  intro t ht
  have hK := mul_nonneg hP hε
  have hS : (P*ε)*t ≤ P*S*ε := by
    simpa [mul_assoc,mul_comm,mul_left_comm] using mul_le_mul_of_nonneg_left ht.2 hK
  exact (scalar_duhamel_gronwall hf hK hBound t ht).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hS) hP)


section Operator
open NormedSpace

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- Variation of constants in a noncommutative real Banach algebra,
with the two exponentials in the correct order. -/
theorem op_duhamel_identity (a b : A) (t : ℝ) :
    exp (t • b) = exp (t • a) +
      ∫ s in (0 : ℝ)..t, exp ((t-s) • a) * (b-a) * exp (s • b) := by
  let +nondep : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  let u : ℝ → A := fun s => exp ((t-s) • a) * exp (s • b)
  let v : ℝ → A := fun s => exp ((t-s) • a) * (b-a) * exp (s • b)
  have hDeriv (s : ℝ) : HasDerivAt u (v s) s := by
    have hLin : HasDerivAt (fun x : ℝ => t-x) (-1 : ℝ) s := (hasDerivAt_id s).const_sub t
    have hL := (hasDerivAt_exp_smul_const a (t-s)).scomp s hLin
    have hR := hasDerivAt_exp_smul_const' b s
    have h := hL.mul hR
    convert h using 1
    · rfl
    · change exp ((t-s) • a) * (b-a) * exp (s • b) =
        ((-1 : ℝ) • (exp ((t-s) • a) * a))*exp (s • b) +
          exp ((t-s) • a) * (b*exp (s • b))
      rw [neg_one_smul]
      noncomm_ring
  have hCL : Continuous (fun s : ℝ => exp ((t-s) • a)) :=
    exp_continuous.comp ((continuous_const.sub continuous_id).smul continuous_const)
  have hCR : Continuous (fun s : ℝ => exp (s • b)) :=
    exp_continuous.comp (continuous_id.smul continuous_const)
  have hInt : Continuous v := (hCL.mul continuous_const).mul hCR
  have hD := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hDeriv s) (hInt.intervalIntegrable 0 t)
  have hEndpoints : u t - u 0 = exp (t • b) - exp (t • a) := by simp [u]
  rw [hEndpoints] at hD
  exact (sub_eq_iff_eq_add.mp hD.symm).trans (add_comm _ _)

/-- The real maximal row operator norm bound follows after taking the
actual operator norm on the algebra of bounded linear maps. -/
theorem op_duhamel_semigroup_bound (a b : A) {P ε S : ℝ} (hP : 0 ≤ P) (hε : 0 ≤ ε)
    (hNear : ‖b-a‖ ≤ ε) (hOrig : ∀ t ∈ Icc 0 S, ‖exp (t • a)‖ ≤ P) :
    ∀ t ∈ Icc 0 S, ‖exp (t • b)‖ ≤ P*Real.exp (P*S*ε) := by
  let +nondep : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  let f : ℝ → ℝ := fun t => ‖exp (t • b)‖
  have hCR : Continuous (fun s : ℝ => exp (s • b)) :=
    exp_continuous.comp (continuous_id.smul continuous_const)
  have hf : Continuous f := hCR.norm
  apply bounded_disabled_semigroup hf hP hε
  intro t ht
  let K : ℝ → A := fun s => exp ((t-s) • a) * (b-a) * exp (s • b)
  have hCL : Continuous (fun s : ℝ => exp ((t-s) • a)) :=
    exp_continuous.comp ((continuous_const.sub continuous_id).smul continuous_const)
  have hKc : Continuous K := (hCL.mul continuous_const).mul hCR
  have hMon (s : ℝ) (hs : s ∈ Icc 0 t) : ‖K s‖ ≤ P*ε*f s := by
    have hTs : t-s ∈ Icc 0 S := ⟨sub_nonneg.mpr hs.2,(sub_le_self _ hs.1).trans ht.2⟩
    have hProd :
        ‖exp ((t-s) • a) * (b-a)‖ ≤ P*ε := by
      exact (norm_mul_le ..).trans
        (mul_le_mul (hOrig _ hTs) hNear (by positivity) hP)
    exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right hProd (by positivity))
  have hInt :
      (∫ s in (0 : ℝ)..t, ‖K s‖) ≤ (∫ s in (0 : ℝ)..t, (P*ε)*f s) :=
    intervalIntegral.integral_mono_on ht.1
      (hKc.norm.intervalIntegrable 0 t) ((continuous_const.mul hf).intervalIntegrable 0 t) hMon
  change ‖exp (t • b)‖ ≤ _
  have hEq : exp (t • b) = exp (t • a) + ∫ s in (0 : ℝ)..t, K s :=
    op_duhamel_identity a b t
  rw [hEq]
  calc
    _ ≤ ‖exp (t • a)‖ + ‖∫ s in (0 : ℝ)..t, K s‖ := norm_add_le ..
    _ ≤ P + (∫ s in (0 : ℝ)..t, ‖K s‖) :=
      add_le_add (hOrig t ht) (intervalIntegral.norm_integral_le_integral_norm ht.1)
    _ ≤ P + (∫ s in (0 : ℝ)..t, (P*ε)*f s) := add_le_add_right hInt P
    _ = _ := by rw [intervalIntegral.integral_const_mul]

end Operator

end JSP960.BookJointSurvival

