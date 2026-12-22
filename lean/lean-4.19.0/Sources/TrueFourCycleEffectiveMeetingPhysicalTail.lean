module

public import TrueFourCycleEffectiveMeetingTermFactorial
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Finset Set
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {I : Type*} [Fintype I] [DecidableEq I]

def effectiveMeetingTerm (l r : Bool) (F G : ℝ→EffectiveEucEnd I) (C : ℝ→Matrix I I ℝ)
    (t s : ℝ) (u v : I) (p : ℕ×ℕ) (z : ℝ) : ℝ :=
  if z<t ∧ z<s then
    (effectiveOperatorMatrix (orderedLinkDyson l z F (fun _=>1) p.1 t) * C z *
     (effectiveOperatorMatrix (orderedLinkDyson r z G (fun _=>1) p.2 s))ᵀ) u v
  else 0

theorem effective_meeting_term_measurable (l r : Bool) (F G : ℝ→EffectiveEucEnd I)
    (C : ℝ→Matrix I I ℝ) (hF : Continuous F) (hG : Continuous G) (hC : Continuous C)
    (t s : ℝ) (u v : I) (p : ℕ×ℕ) :
    Measurable (effectiveMeetingTerm l r F G C t s u v p) := by
  unfold effectiveMeetingTerm
  apply Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
      (measurableSet_lt measurable_id measurable_const)) _ measurable_const
  let A := fun z=>orderedLinkDyson l z F (fun _=>1) p.1 t
  let B := fun z=>orderedLinkDyson r z G (fun _=>1) p.2 s
  let M := fun z=>effectiveMatrixCLM (I:=I) (C z)
  have hA : Continuous A := (effective_ordered_dyson_joint_continuous l F _ hF continuous_const p.1).comp
    (continuous_id.prodMk continuous_const)
  have hB : Continuous B := (effective_ordered_dyson_joint_continuous r G _ hG continuous_const p.2).comp
    (continuous_id.prodMk continuous_const)
  have hM : Continuous M := (effective_matrix_clm_continuous (I:=I)).comp hC
  have hStar : Continuous (fun z=>star (B z)) := effectiveRealAdjoint.continuous.comp hB
  change Measurable (fun z => (effectiveOperatorMatrix (A z) * C z * (effectiveOperatorMatrix (B z))ᵀ) u v)
  simp_rw [←show ∀ z, effectiveOperatorMatrix (A z * M z * star (B z)) =
    effectiveOperatorMatrix (A z) * C z * (effectiveOperatorMatrix (B z))ᵀ from fun z=>by
      rw [effective_operator_matrix_mul,effective_operator_matrix_mul,effective_operator_matrix_adjoint]
      simp only [M, effective_operator_matrix_clm]]
  exact ((effectiveOpEntryCLM u v).continuous.comp ((hA.mul hM).mul hStar)).measurable

theorem effective_meeting_term_physical_bound (l r : Bool)
    (F G : ℝ→EffectiveEucEnd I) (C : ℝ→Matrix I I ℝ) (hF : Continuous F) (hG : Continuous G)
    {t s U V H z : ℝ} (ht : t≤1) (hs : s≤1) (hU : 0≤U) (hV : 0≤V) (hH : 0≤H)
    (hUF : ∀ x,‖F x‖≤U) (hVG : ∀ x,‖G x‖≤V) (hz : z∈Ioc (0:ℝ) 1)
    (hCore : ‖effectiveMatrixCLM (I:=I) (C z)‖≤H) (p : ℕ×ℕ) (u v : I) :
    |effectiveMeetingTerm l r F G C t s u v p z| ≤
      (Real.sqrt (Fintype.card I : ℝ)*‖(1 : EffectiveEucEnd I)‖^2*H) *
        effectiveFactorialLengthWeight U V p := by
  by_cases htz : z<t ∧ z<s
  · rw [effectiveMeetingTerm,ite_eq_left htz]
    exact effective_single_meeting_factorial l r F G (C z) hF hG
      (by rw [abs_of_nonneg (sub_nonneg.mpr htz.1.le)]; linarith [hz.1])
      (by rw [abs_of_nonneg (sub_nonneg.mpr htz.2.le)]; linarith [hz.1])
      hU hV hUF hVG hCore p u v
  · rw [effectiveMeetingTerm,ite_eq_right htz,abs_zero]
    unfold effectiveFactorialLengthWeight
    positivity

theorem effective_meeting_coupled_length_integral_bound (l r : Bool)
    (F G : ℝ→EffectiveEucEnd I) (C : ℝ→Matrix I I ℝ)
    (hF : Continuous F) (hG : Continuous G) (hC : Continuous C)
    {t s U V H : ℝ} (ht : t≤1) (hs : s≤1) (hU : 0≤U) (hV : 0≤V) (hH : 0≤H)
    (hUF : ∀ z,‖F z‖≤U) (hVG : ∀ z,‖G z‖≤V)
    (hCore : ∀ z∈Ioc (0:ℝ) 1,‖effectiveMatrixCLM (I:=I) (C z)‖≤H)
    (u v : I) {K : ℕ} (hK : 2≤K) :
    |(∫ z,∑ p∈(range K) ×ˢ (range K), effectiveMeetingTerm l r F G C t s u v p z ∂effectiveClock) -
      (∫ z,∑ p∈effectiveSharedLengthIndex K, effectiveMeetingTerm l r F G C t s u v p z ∂effectiveClock)| ≤
      (Real.sqrt (Fintype.card I : ℝ)*‖(1 : EffectiveEucEnd I)‖^2*H) *
        Real.exp (2*(U+V))/(2:ℝ)^(K-1) := by
  have hSupp : ∀ᵐ z ∂effectiveClock, z∈Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hBound : ∀ᵐ z ∂effectiveClock, ∀ p,
    |effectiveMeetingTerm l r F G C t s u v p z| ≤
      (Real.sqrt (Fintype.card I : ℝ)*‖(1 : EffectiveEucEnd I)‖^2*H) *
        effectiveFactorialLengthWeight U V p := by
    filter_upwards [hSupp] with z hz p
    exact effective_meeting_term_physical_bound l r F G C hF hG ht hs hU hV hH hUF hVG hz (hCore z hz) p u v
  apply effective_shared_factor_integrated_coupled_tail _ hK _ hU hV (by positivity)
  · intro p _
    apply (integrable_const (_ : ℝ)).mono'
      ((effective_meeting_term_measurable l r F G C hF hG hC t s u v p).aestronglyMeasurable)
    filter_upwards [hBound] with z hz
    exact hz p
  · filter_upwards [hBound] with z hz p _
    exact hz p

#print axioms effective_meeting_coupled_length_integral_bound
end
end JSP960.TrueFourCycle
