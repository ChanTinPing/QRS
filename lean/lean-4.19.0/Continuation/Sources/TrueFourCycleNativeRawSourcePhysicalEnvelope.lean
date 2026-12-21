module

public import TrueFourCycleNativeAbsoluteIntegratedSource
public import TrueFourCycleNativeSimultaneousForcingWiring
public import TrueFourCycleNativeSourceMeasuredPhase
@[expose] public section

/-! The two actual clock normalizations are charged on a unit interval
or a unit square with a triangle indicator. All tested horizons are
deterministic functions of the integration variables; no accepted-prefix
dependent time is substituted. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival.PrefixMixture MeasureTheory Set Filter
open scoped Topology BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def nativeSourceEqualError (n : ℕ) (T : Offer) (z : ℝ)
    (w : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  nativeDisabledConnectedAtPrefix n T (nativeOrderedTriangleRoot T) (fun _=>z) w-
    nativeEffectiveConnectedAtPrefix n T (nativeOrderedTriangleRoot T)
      (native_ordered_triangle_root_injective T) (fun _=>z) w

def nativeSourceOrderedEqualError (n : ℕ) (T : Offer) (ρ : Equiv.Perm (Fin 3)) (z : ℝ)
    (w : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  nativeDisabledConnectedAtPrefix n T (nativeGateRootOrder T ρ) (fun _=>z) w-
    nativeEffectiveConnectedAtPrefix n T (nativeGateRootOrder T ρ)
      (native_gate_root_order_injective T ρ) (fun _=>z) w

def nativeSourceMixedError (n : ℕ) (T : Offer) (ρ : Equiv.Perm (Fin 3)) (t s : ℝ)
    (w : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  nativeDisabledConnectedAtPrefix n T (nativeGateRootOrder T ρ) (nativeGateCutoffs t s) w-
    nativeEffectiveConnectedAtPrefix n T (nativeGateRootOrder T ρ)
      (native_gate_root_order_injective T ρ) (nativeGateCutoffs t s) w

theorem native_source_unit_square_both :
    ∀ᵐ z ∂clockMeasure.prod clockMeasure, z.1∈Ioc (0:ℝ) 1∧z.2∈Ioc (0:ℝ) 1 := by
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  have h : ∀ᵐ x ∂clockMeasure,x∈Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  apply (Measure.ae_prod_iff_ae_ae
    ((measurable_fst measurableSet_Ioc).inter (measurable_snd measurableSet_Ioc))).mpr
  filter_upwards [h] with x hx
  filter_upwards [h] with y hy
  exact ⟨hx,hy⟩

theorem native_source_profile_unit_le_one {h t : ℝ} (hh : 0≤h) (ht : 0≤t) :
    0≤effectiveLinkPhysicalProfile h t∧effectiveLinkPhysicalProfile h t≤1 := by
  have hz : 1≤1+2*h*t := by nlinarith only [mul_nonneg hh ht]
  have hp : 1≤Real.sqrt (1+2*h*t) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hz
  unfold effectiveLinkPhysicalProfile
  exact ⟨by positivity,(div_le_one (by linarith)).mpr hp⟩

def signedPhysicalWeight (E w : ℝ) : ℝ := if 0≤E then w else -w

theorem signed_physical_weight_abs_eq {E w : ℝ} (hw : 0≤w) :
    |signedPhysicalWeight E w|=w := by
  unfold signedPhysicalWeight
  split <;> simp [abs_of_nonneg hw]

theorem signed_physical_weight_mul (E w : ℝ) :
    signedPhysicalWeight E w*E=w*|E| := by
  unfold signedPhysicalWeight
  split
  next h => rw [abs_of_nonneg h]
  next h => rw [abs_of_neg (lt_of_not_ge h)]; ring

set_option maxHeartbeats 10000000 in
theorem eventually_native_raw_sources_physical_weighted (W : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (ρ : Offer→Equiv.Perm (Fin 3)),
      let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
      let D := lowerCommonD n
      (∑ T∈physicalCompleteOffers n,∑ h∈Q.outcomes,Q.weight h*
        (∫ t, Real.sqrt (1+2*D*t)*|nativeSourceOrderedEqualError n T (ρ T) t h| ∂clockMeasure))≤
          Real.sqrt (1+2*D)*nativeConnectedTransferBudget W n
      ∧
      (∑ T∈physicalCompleteOffers n,∑ h∈Q.outcomes,Q.weight h*
        (∫ z,if z.2≤z.1 then effectiveLinkPhysicalProfile D z.1*
              |nativeSourceMixedError n T (ρ T) z.1 z.2 h| else 0
          ∂clockMeasure.prod clockMeasure))≤nativeConnectedTransferBudget W n := by
  classical
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  have hU : ∀ᵐ t ∂clockMeasure,t∈Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have h1 : clockMeasure.real univ≤1 := by simp
  have h2 : (clockMeasure.prod clockMeasure).real univ≤1 := by simp
  filter_upwards [eventually_native_connected_time_integrated_transfer W clockMeasure h1,
    eventually_native_connected_time_integrated_transfer W (clockMeasure.prod clockMeasure) h2,
    eventually_native_effective_connected_measurable_time,native_terminal_integer_bounds] with
      n hRe hRm hTe hNum
  intro ρ Q D
  have hD : 0≤D := by
    dsimp only at hNum
    linarith only [hNum.1]
  constructor
  · let a (_ : Offer) (t : ℝ) : Fin 3→ℝ := fun _=>t
    let w (t : ℝ) := Real.sqrt (1+2*D*t)
    let b (T : Offer) (h : PrefixTrace (lowerCommonSteps n)) (t : ℝ) :=
      signedPhysicalWeight (nativeSourceOrderedEqualError n T (ρ T) t h) (w t)
    have hM (T : Offer) : Measurable (a T) := measurable_pi_lambda _ (fun _=>measurable_id)
    have hW : Measurable w := by fun_prop
    have hB (T : Offer) (h : PrefixTrace (lowerCommonSteps n)) : Measurable (b T h) := by
      have hE : Measurable (fun t=>nativeSourceOrderedEqualError n T (ρ T) t h) :=
        ((native_disabled_connected_measurable_time n T (nativeGateRootOrder T (ρ T)) h).comp (hM T)).sub
        ((hTe T (nativeGateRootOrder T (ρ T)) (native_gate_root_order_injective T (ρ T)) h).comp (hM T))
      exact Measurable.ite (measurableSet_le measurable_const hE) hW hW.neg
    have hBound : ∀ᵐ t ∂clockMeasure,∀ T j,a T t j≤1 := by
      filter_upwards [hU] with t ht _ _
      exact ht.2
    have hWeight : ∀ᵐ t ∂clockMeasure,∀ T∈physicalCompleteOffers n,∀ h∈Q.outcomes,
        |b T h t|≤Real.sqrt (1+2*D) := by
      filter_upwards [hU] with t ht T _ h _
      rw [show |b T h t|=w t from signed_physical_weight_abs_eq (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (by nlinarith only [mul_nonneg hD (sub_nonneg.mpr ht.2)])
    have h := hRe (fun T=>nativeGateRootOrder T (ρ T)) (fun T=>native_gate_root_order_injective T (ρ T)) a b _
      (Real.sqrt_nonneg _) hM hB hBound hWeight
    change (∑ T∈physicalCompleteOffers n,∑ h∈Q.outcomes,Q.weight h*
        |∫ t,b T h t*nativeSourceOrderedEqualError n T (ρ T) t h ∂clockMeasure|)≤_ at h
    have hEq (T : Offer) (h : PrefixTrace (lowerCommonSteps n)) :
        |∫ t,b T h t*nativeSourceOrderedEqualError n T (ρ T) t h ∂clockMeasure|=
          ∫ t,w t*|nativeSourceOrderedEqualError n T (ρ T) t h| ∂clockMeasure := by
      simp only [b,signed_physical_weight_mul]
      exact abs_of_nonneg (integral_nonneg fun t=>mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
    simp_rw [hEq] at h
    exact h
  · let a (_ : Offer) (z : ℝ×ℝ) := nativeGateCutoffs z.1 z.2
    let w (z : ℝ×ℝ) := effectiveLinkPhysicalProfile D z.1
    let b (T : Offer) (h : PrefixTrace (lowerCommonSteps n)) (z : ℝ×ℝ) :=
      if z.2≤z.1 then signedPhysicalWeight (nativeSourceMixedError n T (ρ T) z.1 z.2 h) (w z) else 0
    have hM (T : Offer) : Measurable (a T) := by
      apply measurable_pi_lambda
      intro i
      fin_cases i <;> simp [a,nativeGateCutoffs,measurable_fst,measurable_snd]
    have hW : Measurable w := by unfold w effectiveLinkPhysicalProfile; fun_prop
    have hB (T : Offer) (h : PrefixTrace (lowerCommonSteps n)) : Measurable (b T h) := by
      have hE : Measurable (fun z : ℝ×ℝ=>nativeSourceMixedError n T (ρ T) z.1 z.2 h) :=
        ((native_disabled_connected_measurable_time n T (nativeGateRootOrder T (ρ T)) h).comp (hM T)).sub
        ((hTe T (nativeGateRootOrder T (ρ T)) (native_gate_root_order_injective T (ρ T)) h).comp (hM T))
      exact Measurable.ite (measurableSet_le measurable_snd measurable_fst)
        (Measurable.ite (measurableSet_le measurable_const hE) hW hW.neg) measurable_const
    have hBound : ∀ᵐ z ∂clockMeasure.prod clockMeasure,∀ T j,a T z j≤1 := by
      filter_upwards [native_source_unit_square_both] with z hz T j
      fin_cases j <;> simp [a,nativeGateCutoffs,hz.1.2,hz.2.2]
    have hWeight : ∀ᵐ z ∂clockMeasure.prod clockMeasure,∀ T∈physicalCompleteOffers n,∀ h∈Q.outcomes,|b T h z|≤1 := by
      filter_upwards [native_source_unit_square_both] with z hz T _ h _
      by_cases htz : z.2≤z.1
      · simp only [b,if_pos htz]
        rw [signed_physical_weight_abs_eq (by unfold w effectiveLinkPhysicalProfile; positivity)]
        exact (native_source_profile_unit_le_one hD hz.1.1.le).2
      · simp [b,htz]
    have h := hRm (fun T=>nativeGateRootOrder T (ρ T))
      (fun T=>native_gate_root_order_injective T (ρ T)) a b 1 (by norm_num) hM hB hBound hWeight
    change (∑ T∈physicalCompleteOffers n,∑ h∈Q.outcomes,Q.weight h*
        |∫ z,b T h z*nativeSourceMixedError n T (ρ T) z.1 z.2 h ∂clockMeasure.prod clockMeasure|)≤_ at h
    have hEq (T : Offer) (h : PrefixTrace (lowerCommonSteps n)) :
        |∫ z,b T h z*nativeSourceMixedError n T (ρ T) z.1 z.2 h ∂clockMeasure.prod clockMeasure|=
        ∫ z,if z.2≤z.1 then w z*|nativeSourceMixedError n T (ρ T) z.1 z.2 h| else 0
          ∂clockMeasure.prod clockMeasure := by
      have hPt : (fun z : ℝ×ℝ=>b T h z*nativeSourceMixedError n T (ρ T) z.1 z.2 h)=
        fun z=>if z.2≤z.1 then w z*|nativeSourceMixedError n T (ρ T) z.1 z.2 h| else 0 := by
        funext z
        by_cases hz : z.2≤z.1 <;> simp [b,hz,signed_physical_weight_mul]
      rw [hPt]
      apply abs_of_nonneg
      apply integral_nonneg
      intro z
      change 0 ≤ (if z.2≤z.1 then w z*|nativeSourceMixedError n T (ρ T) z.1 z.2 h| else 0)
      split
      · exact mul_nonneg (by unfold w effectiveLinkPhysicalProfile; positivity) (abs_nonneg _)
      · exact le_rfl
    simp_rw [hEq,one_mul] at h
    exact h

end
end JSP960.TrueFourCycle
