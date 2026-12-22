module

public import TrueFourCycleEffectiveDuhamelSeriesChart
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory intervalIntegral
noncomputable section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [CompleteSpace A] in
theorem effective_duhamel_kernel_add (right : Bool) (P : A) (R f g : ℝ→A)
    (hR : Continuous R) (hf : Continuous f) (hg : Continuous g) (a b : ℝ) :
    effectiveDuhamelKernel right P R (fun t=>f t+g t) a b =
    effectiveDuhamelKernel right P R f a b + effectiveDuhamelKernel right P R g a b := by
  have hK : Continuous (fun s=>effectiveFlatBackward P b s) :=
    continuous_const.add ((((Real.continuous_exp.comp (continuous_id.sub continuous_const)).sub
      continuous_const)).smul continuous_const)
  cases right
  · simp only [effectiveDuhamelKernel,Bool.false_eq_true,ite_false,mul_add]
    rw [intervalIntegral.integral_add
      (f := fun s => effectiveFlatBackward P b s * R s * f s)
      (g := fun s => effectiveFlatBackward P b s * R s * g s)
      ((hK.mul hR).mul hf |>.intervalIntegrable a b)
      ((hK.mul hR).mul hg |>.intervalIntegrable a b), neg_add]
  · simp only [effectiveDuhamelKernel,ite_true,add_mul]
    rw [intervalIntegral.integral_add
      (f := fun s => f s * R s * effectiveFlatBackward P b s)
      (g := fun s => g s * R s * effectiveFlatBackward P b s)
      ((hf.mul hR).mul hK |>.intervalIntegrable a b)
      ((hg.mul hR).mul hK |>.intervalIntegrable a b), neg_add]

def effectiveDuhamelMap (right : Bool) (P : A) (R : ℝ→A) (hR : Continuous R) (a : ℝ) :
    C(ℝ,A)→+C(ℝ,A) where
  toFun f := ⟨effectiveDuhamelKernel right P R f a,
    effective_duhamel_kernel_continuous right P R f hR f.continuous a⟩
  map_zero' := by
    ext b
    change effectiveDuhamelKernel right P R (fun _=>0) a b=0
    cases right <;> simp [effectiveDuhamelKernel]
  map_add' := by
    intro f g
    ext b
    exact effective_duhamel_kernel_add right P R f g hR f.continuous g.continuous a b

def effectiveFlatForwardCurve (P : A) (a : ℝ) : C(ℝ,A) :=
  ⟨fun b=>effectiveFlatBackward P b a,
    continuous_const.add ((((Real.continuous_exp.comp (continuous_const.sub continuous_id)).sub
      continuous_const)).smul continuous_const)⟩

def effectiveDysonCurve (right : Bool) (a : ℝ) (F : ℝ→A) (hF : Continuous F)
    {C : ℝ} (hC : 0≤C) (hBound : ∀ t, ‖F t‖≤C) : C(ℝ,A) :=
  ⟨effectiveOrderedEvolution right a F,
    continuous_iff_continuousAt.mpr fun t=>
      (effective_ordered_evolution_deriv right a F hF hC hBound t).continuousAt⟩

theorem effective_actual_duhamel_finite_expansion (right : Bool) (P : A) (hP : P*P=P)
    (R : ℝ→A) (hR : Continuous R) (a C : ℝ) (hC : 0≤C)
    (hBound : ∀ t,‖P+R t‖≤C) (j : ℕ) :
    let E := effectiveDysonCurve right a (fun t=>P+R t) (continuous_const.add hR) hC hBound
    let L := effectiveDuhamelMap right P R hR a
    E = (∑ k ∈ Finset.range j,effectiveDuhamelIterate L (effectiveFlatForwardCurve P a) k) +
      effectiveDuhamelIterate L E j := by
  let E := effectiveDysonCurve right a (fun t=>P+R t) (continuous_const.add hR) hC hBound
  let L := effectiveDuhamelMap right P R hR a
  have hEq : E = effectiveFlatForwardCurve P a + L E := by
    ext b
    exact effective_dyson_flat_exact right P hP R hR a b C hC hBound
  exact effective_duhamel_finite_perturbation L _ E hEq j

#print axioms effective_actual_duhamel_finite_expansion
end
end JSP960.TrueFourCycle
