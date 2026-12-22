module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedFirstKernel
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open MeasureTheory Set NormedSpace intervalIntegral
open scoped Classical Interval BigOperators
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem degree_gate_signed_exp_second_increment (A : V→L[ℝ] V) (t B : ℝ) (v : V)
    (ht : 0≤t) (hB : 0≤B)
    (hOp : ∀ x∈Icc 0 t, ‖exp ((-x) • A)‖≤B) :
    ‖(exp ((-t) • A)) v-v+t • (A v)‖ ≤ B*t^2*‖A (A v)‖ := by
  let E : ℝ→V→L[ℝ] V := fun s=>exp ((-s) • A)
  have hC : Continuous E := by
    have hCont : Continuous (exp : (V →L[ℝ] V) → (V →L[ℝ] V)) :=
      continuous_iff_continuousAt.mpr (fun a => (exp_analytic (𝕂 := ℝ) a).continuousAt)
    exact hCont.comp (continuous_id.neg.smul continuous_const)
  let F := fun x : ℝ=>E x v+(x • A v)
  have hDiff (s : ℝ) : HasDerivAt F (A v-E s (A v)) s := by
    have h1 := (hasDerivAt_exp_smul_const A (-s)).scomp s (hasDerivAt_id s).neg
    have h2 := h1.clm_apply (hasDerivAt_const s v)
    have h3 := h2.add ((hasDerivAt_id s).smul_const (A v))
    -- Normalize the derivative after composing with negation, not by definitional reduction.
    simpa [F,E,Pi.add_def,ContinuousLinearMap.comp_apply, sub_eq_add_neg, add_comm] using h3
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    ((hC.clm_apply continuous_const).add (continuous_id.smul continuous_const)).continuousOn
    (fun s _=>hDiff s)
    ((continuous_const.sub (hC.clm_apply continuous_const)).intervalIntegrable 0 t)
  have h0 : F 0=v := by simp [F,E,exp_zero]
  change (∫ y in (0:ℝ)..t, A v-E y (A v)) = F t-F 0 at hInt
  rw [h0] at hInt
  change ‖E t v-v+t • A v‖ ≤ _
  rw [sub_add_eq_add_sub,←show F t=E t v+t • A v from rfl,←hInt]
  have hSup (s : ℝ) (hs : s∈Ι (0:ℝ) t) : ‖A v-E s (A v)‖≤ B*t*‖A (A v)‖ := by
    rw [norm_sub_rev]
    have hT : s∈Icc 0 t := by simpa only [uIcc_of_le ht] using uIoc_subset_uIcc hs
    exact (degree_gate_signed_exp_increment A s B (A v) hT.1 hB
      (fun u hu=>hOp u ⟨hu.1,hu.2.trans hT.2⟩)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT.2 hB) (norm_nonneg _))
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const hSup
  rw [sub_zero,abs_of_nonneg ht] at hb
  exact hb.trans_eq (by ring)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
