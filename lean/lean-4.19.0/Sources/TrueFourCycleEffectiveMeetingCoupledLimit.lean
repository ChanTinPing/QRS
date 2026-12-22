module

public import TrueFourCycleEffectiveMeetingPhysicalTail
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Filter Set Finset
open scoped BigOperators Topology
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem effective_shared_factor_coupled_integral_limit
    (l r : Bool) (F G : ℝ→EffectiveEucEnd I) (C : ℝ→Matrix I I ℝ)
    (hF : Continuous F) (hG : Continuous G) (hC : Continuous C)
    {t s U V H : ℝ} (ht : t≤1) (hs : s≤1) (hU : 0≤U) (hV : 0≤V) (hH : 0≤H)
    (hUF : ∀ z,‖F z‖≤U) (hVG : ∀ z,‖G z‖≤V)
    (hCore : ∀ z∈Ioc (0:ℝ) 1,‖effectiveMatrixCLM (I:=I) (C z)‖≤H) (u v : I) :
    Tendsto (fun K : ℕ=>∫ z,∑ p∈effectiveSharedLengthIndex K,
      effectiveMeetingTerm l r F G C t s u v p z ∂effectiveClock) atTop
      (𝓝 (∫ z, if z<t ∧ z<s then
        (effectiveOperatorMatrix (effectiveOrderedEvolution l z F t) * C z *
          (effectiveOperatorMatrix (effectiveOrderedEvolution r z G s))ᵀ) u v
        else 0 ∂effectiveClock)) := by
  let f := effectiveMeetingTerm l r F G C t s u v
  let R := fun K : ℕ=>∫ z,∑ p∈(Finset.range K) ×ˢ (Finset.range K), f p z ∂effectiveClock
  let S := fun K : ℕ=>∫ z,∑ p∈effectiveSharedLengthIndex K, f p z ∂effectiveClock
  let B := (Real.sqrt (Fintype.card I : ℝ)*‖(1 : EffectiveEucEnd I)‖^2*H)*Real.exp (2*(U+V))
  let J := ∫ z, if z<t ∧ z<s then
    (effectiveOperatorMatrix (effectiveOrderedEvolution l z F t) * C z *
      (effectiveOperatorMatrix (effectiveOrderedEvolution r z G s))ᵀ) u v
    else 0 ∂effectiveClock
  have hR : Tendsto R atTop (𝓝 J) := by
    have hMain := effective_signed_meeting_integrated_limit l r F G C hF hG hC ht hs hU hV hH hUF hVG hCore u v
    suffices heq : ∀ K z, (∑ p∈Finset.range K ×ˢ Finset.range K, f p z) = if z<t ∧ z<s then
        (∑ i∈Finset.range K,∑ j∈Finset.range K,
          effectiveOperatorMatrix (orderedLinkDyson l z F (fun _=>1) i t)*C z*
            (effectiveOperatorMatrix (orderedLinkDyson r z G (fun _=>1) j s))ᵀ) u v
        else 0 by
      unfold R
      simp_rw [heq]
      exact hMain
    intro K z
    by_cases h : z<t ∧ z<s
    · simp only [f, effectiveMeetingTerm, ite_eq_left h, Finset.sum_product, Matrix.sum_apply]
    · simp [f, effectiveMeetingTerm,h]
  have hTail : Tendsto (fun K=>R K-S K) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (g:=fun K : ℕ=>2*B*(1/2:ℝ)^K) (Eventually.of_forall (fun _=>norm_nonneg _)) ?_ ?_
    · show ∀ᶠ K in atTop, ‖R K-S K‖≤2*B*(1/2:ℝ)^K
      filter_upwards [eventually_ge_atTop (2:ℕ)] with K hK
      rw [Real.norm_eq_abs]
      have ht := effective_meeting_coupled_length_integral_bound l r F G C hF hG hC ht hs hU hV hH hUF hVG hCore u v hK
      refine ht.trans (le_of_eq ?_)
      have he : K-1+1=K := by omega
      calc
        B/(2:ℝ)^(K-1) = 2*B/(2:ℝ)^K := by
          have hp := congrArg (fun j : ℕ=>(2:ℝ)^j) he
          change (2:ℝ)^(K-1+1)=(2:ℝ)^K at hp
          rw [pow_succ] at hp
          rw [←hp]; ring
        _ = 2*B*(1/2:ℝ)^K := by rw [div_pow,one_pow]; ring
    · have h := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x:=(1/2:ℝ)) (by norm_num)
      simpa using tendsto_const_nhds (x:=2*B) |>.mul h
  have hTransfer := hR.sub hTail
  simpa only [sub_zero, sub_sub_cancel] using hTransfer

#print axioms effective_shared_factor_coupled_integral_limit
end
end JSP960.TrueFourCycle
