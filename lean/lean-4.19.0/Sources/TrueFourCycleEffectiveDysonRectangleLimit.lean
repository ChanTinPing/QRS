module

public import TrueFourCycleEffectivePhysicalDyson
public import TrueFourCycleEffectiveRectangularArms
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Filter
open scoped BigOperators Topology
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem effective_operator_matrix_continuous :
    Continuous (fun T : EffectiveEucEnd I=>effectiveOperatorMatrix T) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (effectiveOpEntryCLM i j).continuous

theorem effective_operator_matrix_sum {J : Type*} (s : Finset J) (f : J→EffectiveEucEnd I) :
    effectiveOperatorMatrix (∑ j∈s,f j) = ∑ j∈s,effectiveOperatorMatrix (f j) := by
  ext i j
  change effectiveOpEntryCLM i j (∑ j∈s,f j)=_
  rw [Matrix.sum_apply]
  exact map_sum (effectiveOpEntryCLM i j) f s

theorem effective_signed_arm_matrix_partial_sums
    (right : Bool) (a b : ℝ) (F : ℝ→EffectiveEucEnd I)
    (hF : Continuous F) {B : ℝ} (hB : 0≤B) (hFb : ∀ t,‖F t‖≤B) :
    Tendsto (fun K : ℕ=> ∑ j∈Finset.range K,
      effectiveOperatorMatrix (orderedLinkDyson right a F (fun _=>1) j b))
      atTop (𝓝 (effectiveOperatorMatrix (effectiveOrderedEvolution right a F b))) := by
  have h := (effective_ordered_dyson_summable right a F hF hB hFb b).hasSum.tendsto_sum_nat
  simpa only [Function.comp_def,effective_operator_matrix_sum,effectiveOrderedEvolution] using
    ((effective_operator_matrix_continuous (I:=I)).continuousAt.tendsto.comp h)

theorem effective_signed_meeting_rectangle_limit
    (l r : Bool) (a b c : ℝ) (F G : ℝ→EffectiveEucEnd I) (A : Matrix I I ℝ)
    (hF : Continuous F) (hG : Continuous G)
    {B D : ℝ} (hB : 0≤B) (hD : 0≤D) (hFb : ∀ t,‖F t‖≤B) (hGb : ∀ t,‖G t‖≤D) :
    Tendsto (fun K : ℕ=>∑ i∈Finset.range K,∑ j∈Finset.range K,
      effectiveOperatorMatrix (orderedLinkDyson l a F (fun _=>1) i b) *
      A*(effectiveOperatorMatrix (orderedLinkDyson r a G (fun _=>1) j c))ᵀ)
      atTop (𝓝 (effectiveOperatorMatrix (effectiveOrderedEvolution l a F b)*A*
        (effectiveOperatorMatrix (effectiveOrderedEvolution r a G c))ᵀ)) := by
  have hL := effective_signed_arm_matrix_partial_sums l a b F hF hB hFb
  have hR := effective_signed_arm_matrix_partial_sums r a c G hG hD hGb
  have hT : Continuous (fun M : Matrix I I ℝ=>Mᵀ) := by
    exact continuous_pi (fun i=>continuous_pi (fun j=>(continuous_apply i).comp (continuous_apply j)))
  have h := (hL.mul (show Tendsto (fun _ : ℕ=>A) atTop (𝓝 A) from tendsto_const_nhds)).mul (hT.continuousAt.tendsto.comp hR)
  simpa only [effective_signed_rectangular_arms, Function.comp_def] using h

#print axioms effective_signed_meeting_rectangle_limit
end
end JSP960.TrueFourCycle
