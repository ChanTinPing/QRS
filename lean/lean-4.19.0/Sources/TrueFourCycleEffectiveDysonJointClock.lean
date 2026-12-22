module

public import TrueFourCycleEffectiveDysonSolution
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.MeasureTheory.Integral.Bochner.Set
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Filter intervalIntegral
open scoped Topology
noncomputable section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [CompleteSpace A] in
/-- An affine rescaling to one compact interval makes the two moving
clock cutoffs simultaneous parameters of an ordinary set integral. -/
theorem effective_clock_interval_joint_continuous (F : ℝ→ℝ→A)
    (hF : Continuous (Function.uncurry F)) :
    Continuous (fun p : ℝ×ℝ => ∫ s in p.1..p.2,F p.1 s) := by
  let G : (ℝ×ℝ)→ℝ→A := fun p s =>F p.1 (p.1+(p.2-p.1)*s)
  have hG : Continuous (Function.uncurry G) := by
    have hK : Continuous (fun z : (ℝ×ℝ)×ℝ => (z.1.1,z.1.1+(z.1.2-z.1.1)*z.2)) := by
      fun_prop
    exact hF.comp hK
  have hMain : Continuous (fun p =>∫ s in Icc (0:ℝ) 1,G p s) :=
    continuous_parametric_integral_of_continuous (μ:=volume) hG isCompact_Icc
  have hEq (p : ℝ×ℝ) : (∫ s in p.1..p.2,F p.1 s) =
      (p.2-p.1) • (∫ s in Icc (0:ℝ) 1,G p s) := by
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    unfold G
    rw [smul_integral_comp_add_mul]
    simp only [mul_zero,add_zero,mul_one]
    rw [add_sub_cancel]
  simp_rw [hEq]
  exact (continuous_snd.sub continuous_fst).smul hMain

omit [CompleteSpace A] in
theorem effective_ordered_dyson_joint_continuous
    (right : Bool) (F f : ℝ→A) (hF : Continuous F) (hf : Continuous f) (k : ℕ) :
    Continuous (fun p : ℝ×ℝ => orderedLinkDyson right p.1 F f k p.2) := by
  induction k with
  | zero => exact hf.comp continuous_snd
  | succ k ih =>
    have hUse : Continuous (fun p : ℝ×ℝ=>F p.2) := hF.comp continuous_snd
    cases right
    · exact effective_clock_interval_joint_continuous
        (fun a s=>-(F s*orderedLinkDyson false a F f k s)) (hUse.mul ih).neg
    · exact effective_clock_interval_joint_continuous
        (fun a s=>-(orderedLinkDyson true a F f k s*F s)) (ih.mul hUse).neg

theorem effective_ordered_evolution_joint_continuous
    (right : Bool) (F : ℝ→A) (hF : Continuous F)
    {C : ℝ} (hC : 0≤C) (hB : ∀ t,‖F t‖≤C) :
    Continuous (fun p : ℝ×ℝ => effectiveOrderedEvolution right p.1 F p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let D := |p.2-p.1|+1
  let S := {q : ℝ×ℝ | |q.2-q.1|<D}
  have hS : IsOpen S := isOpen_lt (continuous_snd.sub continuous_fst).abs continuous_const
  have hp : p∈S := by dsimp [S,D]; linarith
  have hD : 0≤D := by dsimp [D]; positivity
  have h : ContinuousOn
      (fun q : ℝ×ℝ => ∑' k, orderedLinkDyson right q.1 F (fun _ => 1) k q.2) S := by
    apply continuousOn_tsum
      (u:=fun k=>‖(1:A)‖*((C*D)^k/(k.factorial:ℝ)))
    · intro k
      exact (effective_ordered_dyson_joint_continuous right F _ hF continuous_const k).continuousOn
    · exact (Real.summable_pow_div_factorial (C*D)).mul_left _
    · intro k q hq
      have hh := effective_ordered_dyson_factorial right q.1 F (fun _=>(1:A)) hF continuous_const hC
        hB (fun _=>le_rfl) k q.2
      calc
        _ ≤ _ := hh
        _ ≤ ‖(1:A)‖*C^k*D^k/(k.factorial:ℝ) := by
          gcongr
          exact (show |q.2-q.1|<D from hq).le
        _ = _ := by rw [mul_pow]; ring
  exact h.continuousAt (hS.mem_nhds hp)

#print axioms effective_ordered_evolution_joint_continuous
end
end JSP960.TrueFourCycle
