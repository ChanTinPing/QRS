module

public import TrueFourCycleRestorePassiveForecast
public import TrueFourCycleEffectiveSpokeBudget
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory JSP960.BookPrivateCavity intervalIntegral
open scoped BigOperators
noncomputable section

/-- The negative leading change of a live face, plus the two positive
    linear-in-center changes. This signed scalar is independent of
    the fourth rim vertex. -/
def restoreHomogeneousSingleGate (D c : ℝ) : ℝ :=
  let Q := benchmark D 1;
  -Q^2*(∫ s in (0:ℝ)..1,benchmark D s)+
    2*c*Q*(∫ s in (0:ℝ)..1,(benchmark D s)^2)

theorem restore_benchmark_unit_bounded (D t : ℝ) (hD : 0<D) (ht : 0≤t) :
    0<benchmark D t ∧ benchmark D t≤1 := by
  refine ⟨benchmark_pos hD.le ht,?_⟩
  have hOne : 1≤1+2*D*t := by nlinarith only [mul_nonneg hD.le ht]
  have hs : 1≤Real.sqrt (1+2*D*t) := Real.one_le_sqrt.mpr hOne
  exact (inv_le_one₀ (show 0<Real.sqrt (1+2*D*t) by linarith)).mpr hs

theorem restore_single_gate_scalar_bound (D c : ℝ) (hD : 0<D) (hc : 0≤c)
    (hcQ : c≤2*benchmark D 1) :
    |restoreHomogeneousSingleGate D c|≤10*(benchmark D 1)^2*(2*D)^(-1/2:ℝ) := by
  let Q := benchmark D 1
  let I := ∫ s in (0:ℝ)..1,benchmark D s
  let J := ∫ s in (0:ℝ)..1,(benchmark D s)^2
  have hQ : 0<Q := benchmark_pos hD.le (by norm_num)
  have hC : ContinuousOn (benchmark D) (Icc (0:ℝ) 1) := by
    unfold benchmark
    apply ContinuousOn.inv₀
    · exact (Real.continuous_sqrt.comp (by fun_prop : Continuous (fun s : ℝ=>1+2*D*s))).continuousOn
    · intro s hs
      have h := mul_nonneg hD.le hs.1
      exact (Real.sqrt_pos.mpr (by nlinarith only [h])).ne'
  have hI0 : 0≤I := intervalIntegral.integral_nonneg (by norm_num)
    (fun s hs=>(restore_benchmark_unit_bounded D s hD hs.1).1.le)
  have hJ0 : 0≤J := intervalIntegral.integral_nonneg (by norm_num) (fun _ _=>sq_nonneg _)
  have hJI : J≤I := intervalIntegral.integral_mono_on (by norm_num)
    ((hC.pow 2).intervalIntegrable_of_Icc (by norm_num)) (hC.intervalIntegrable_of_Icc (by norm_num))
    (fun s hs=>by
      obtain ⟨hb0,hb1⟩ := restore_benchmark_unit_bounded D s hD hs.1
      nlinarith only [mul_le_mul_of_nonneg_left hb1 hb0.le])
  have hB := benchmark_power_integral_budget hD (by norm_num : (0:ℝ)≤1)
    (show (0:ℝ)≤1 by norm_num) (show (1:ℝ)<2 by norm_num)
  have hI : I≤2*(2*D)^(-1/2:ℝ) := by
    calc
      _ ≤ (2*D)^(-1/2:ℝ)/(1/2:ℝ) := by
        simpa only [I, Real.rpow_one, Real.one_rpow, mul_one,
          show (1:ℝ)-1/2=1/2 by norm_num] using hB
      _ = _ := by ring
  have hAux : 2*c*Q*J≤4*Q^2*I := by
    calc
      _ ≤ 2*c*Q*I := mul_le_mul_of_nonneg_left hJI (by positivity)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hcQ (show 0≤2*Q*I by positivity)]
  change |-Q^2*I+2*c*Q*J|≤_
  calc
    _ ≤ |-Q^2*I|+|2*c*Q*J| := abs_add_le _ _
    _ = Q^2*I+2*c*Q*J := by
      rw [show -Q^2*I=-(Q^2*I) by ring,abs_neg,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    _ ≤ _ := by nlinarith only [hAux,mul_le_mul_of_nonneg_left hI (show 0≤Q^2 by positivity)]

/-- Exact fourth-vertex deletion from the signed Gram, including the
    face's third vertex. The two chord endpoints contribute exactly zero. -/
theorem restore_single_face_fourth_index {V : Type*} [Fintype V] [DecidableEq V]
    (B : V→V→ℝ) (hDiag : ∀ x,B x x=0) (a b c : V)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    (∑ z ∈ (univ : Finset V)\{a,b,c},B a z*B z c) =
      signedSquare B a c-B a b*B b c := by
  classical
  let U : Finset V := {a,b,c}
  let f (z : V) := B a z*B z c
  have hU : ∑ z∈U,f z=f b := by
    have h₁ : a∉({b,c}:Finset V) := by simp [hab,hac]
    have h₂ : b∉({c}:Finset V) := by simp [hbc]
    simp only [U,sum_insert h₁,sum_insert h₂,sum_singleton,f,hDiag,zero_mul,mul_zero,zero_add,add_zero]
  have hAll := sum_sdiff (subset_univ U) (f := f)
  change ∑ z ∈ (univ : Finset V)\U,f z=signedSquare B a c-f b
  unfold signedSquare
  change _=(∑ z,f z)-f b
  rw [hU] at hAll
  linarith only [hAll]

end
end JSP960.TrueFourCycle
