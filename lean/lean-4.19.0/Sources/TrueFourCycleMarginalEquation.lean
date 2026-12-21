module

public import TrueFourCycleGateActivation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
@[expose] public section

/-! Genuine one-resource evolution in the independent raw clock
representation. Its forcing is simultaneous eligibility in the
physical process with exactly the proposed type globally disabled. -/
namespace JSP960.TrueFourCycle
open TerminalInvariants RemovalProcess RemovalTerminalLaw MeasureTheory Filter Set
open scoped BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance : BEq Edge := instBEqOfDecidableEq
local instance (P : Prop) : Decidable P := Classical.propDecidable P
local notation "U₁" => BookPrivateCavity.clockMeasure

def rawResourceMarginal (S : Finset Offer) (g : Graph) (e : Edge) (t : ℝ) : ℝ :=
  ∫ x, offSurvival S.toList (rosterClock S x) g e t ∂(PriorityClockLaw.clockMeasure U₁)

def gateEligibilityMean (S : Finset Offer) (g : Graph) (T : Offer) (t : ℝ) : ℝ :=
  ∫ x, rawGateEligibility S g T t x ∂(PriorityClockLaw.clockMeasure U₁)

def physicalMarginalForcing (S : Finset Offer) (g : Graph) (e : Edge) (s : ℝ) : ℝ :=
  ∑ u ∈ S.filter (fun u => e ∈ u.edges), gateEligibilityMean (S.erase u) g u s

/-- The original loss identity after averaging, before any
differentiability, normalization, or approximation. -/
theorem rawResourceMarginal_integral (S : Finset Offer) (g : Graph) (hg : g.Nodup)
    (e : Edge) {t : ℝ} (ht : t ≤ 1) :
    pind (e ∈ g) - rawResourceMarginal S g e t =
      ∑ u ∈ S.filter (fun u => e ∈ u.edges), ∫ s in Ioc 0 t, gateEligibilityMean (S.erase u) g u s := by
  let μ : Measure (S → ℝ) := PriorityClockLaw.clockMeasure U₁
  letI : IsProbabilityMeasure μ := by unfold μ PriorityClockLaw.clockMeasure; infer_instance
  have hInt : Integrable (fun x => offSurvival S.toList (rosterClock S x) g e t) μ :=
    integrable_scan_bit _ (measurable_offSurvival_array S g e t)
  have hA (u : Offer) : Integrable (rawAcceptance S g u t) μ :=
    integrable_scan_bit _ (measurable_rawAcceptance S g u t)
  have hF (x : S → ℝ) :
      pind (e ∈ g) - offSurvival S.toList (rosterClock S x) g e t =
        ∑ u ∈ S.filter (fun u => e ∈ u.edges), rawAcceptance S g u t x := by
    rw [raw_resource_conservation S (rosterClock S x) g hg e t,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro u _
    by_cases h : e ∈ u.edges
    · simp only [h,if_true,true_and,rawAcceptance]
    · simp [h,pind]
  have hh := congrArg (fun K => ∫ x, K x ∂μ) (funext hF)
  dsimp only at hh
  rw [integral_sub (integrable_const _) hInt,integral_const,
    show μ.real Set.univ = 1 by simp,one_smul,
    integral_finset_sum _ (fun u _ => hA u)] at hh
  unfold rawResourceMarginal
  rw [hh]
  apply Finset.sum_congr rfl
  intro u hu
  exact uniform_gate_acceptance_integral S g u (Finset.mem_filter.mp hu).1 ht

private theorem rawGateEligibility_measurable_at (S : Finset Offer)
    (g : Graph) (T : Offer) (t : ℝ) :
    Measurable (rawGateEligibility S g T t) :=
  (measurable_rawGateEligibility S g T).comp
    (measurable_id.prodMk measurable_const)

private theorem eligibility_unchanged (S : Finset Offer)
    (g : Graph) (T : Offer) (x : S → ℝ) {s t : ℝ} (hst : s ≤ t)
    (h : ∀ i : S, x i ∉ Ioc s t) :
    rawGateEligibility S g T t x = rawGateEligibility S g T s x := by
  unfold rawGateEligibility openedOrder
  have hF : S.toList.filter (fun u => decide (rosterClock S x u ≤ t)) =
      S.toList.filter (fun u => decide (rosterClock S x u ≤ s)) := by
    apply List.filter_congr
    intro u hu
    have hu' := Finset.mem_toList.mp hu
    have hp : x ⟨u,hu'⟩ ≤ t ↔ x ⟨u,hu'⟩ ≤ s := by
      constructor
      · intro ht
        by_contra! hn
        exact h ⟨u,hu'⟩ ⟨hn,ht⟩
      · exact fun H => H.trans hst
    have hp' : rosterClock S x u ≤ t ↔ rosterClock S x u ≤ s := by
      simpa only [rosterClock,dif_pos hu'] using hp
    exact congrArg (fun P : Prop => @decide P (Classical.propDecidable P)) (propext hp')
  rw [hF]

/-- A single cutoff-time probability is continuous without any
differential approximation: on the original shared raw tape it can
change only if a clock opened in the intervening interval. -/
theorem gateEligibilityMean_lipschitz (S : Finset Offer) (g : Graph) (T : Offer) :
    LipschitzWith (S.card : NNReal) (gateEligibilityMean S g T) := by
  let μ : Measure (S → ℝ) := PriorityClockLaw.clockMeasure U₁
  letI : IsProbabilityMeasure μ := by unfold μ PriorityClockLaw.clockMeasure; infer_instance
  let F (s : ℝ) (x : S → ℝ) := rawGateEligibility S g T s x
  have hf (s : ℝ) : Integrable (F s) μ := integrable_scan_bit _
    (rawGateEligibility_measurable_at S g T s)
  have hA {s t : ℝ} (h : s ≤ t) :
      |gateEligibilityMean S g T t - gateEligibilityMean S g T s| ≤ (S.card:ℝ)*(t-s) := by
    let B (i : S) (x : S → ℝ) := pind (x i ∈ Ioc s t)
    have hb (i : S) : Integrable (B i) μ := by
      have he : B i = ((fun x => x i) ⁻¹' (Ioc s t)).indicator (fun _ => (1:ℝ)) := by
        funext x
        by_cases hx : x i ∈ Ioc s t
        · rw [Set.indicator_of_mem (show x ∈ ((fun x => x i) ⁻¹' (Ioc s t)) from hx)]
          simp only [B,pind,hx,if_true]
        · rw [Set.indicator_of_not_mem (show x ∉ ((fun x => x i) ⁻¹' (Ioc s t)) from hx)]
          simp only [B,pind,hx,if_false]
      rw [he]
      exact (integrable_const (1:ℝ)).indicator ((measurable_pi_apply i) measurableSet_Ioc)
    have hPoint (x : S → ℝ) : |F t x - F s x| ≤ ∑ i : S, B i x := by
      by_cases hEx : ∃ i : S, x i ∈ Ioc s t
      · obtain ⟨i,hi⟩ := hEx
        have hi₁ : B i x = 1 := by simp only [B,pind,hi,if_true]
        have hf₁ : |F t x - F s x| ≤ 1 := by
          unfold F rawGateEligibility pind
          split <;> split <;> norm_num
        refine hf₁.trans ?_
        rw [← hi₁]
        exact Finset.single_le_sum (f := fun j : S => B j x) (fun j _ => by
          change 0 ≤ pind (x j ∈ Ioc s t)
          unfold pind
          split <;> norm_num) (Finset.mem_univ i)
      · have hp := eligibility_unchanged S g T x h
          (fun i hi => hEx ⟨i,hi⟩)
        change F t x = F s x at hp
        rw [hp,sub_self,abs_zero]
        exact Finset.sum_nonneg (fun i _ => by unfold B pind; split <;> norm_num)
    have hB (i : S) : (∫ x, B i x ∂μ) ≤ t-s := by
      have he : B i = ((fun x => x i) ⁻¹' (Ioc s t)).indicator (fun _ => (1:ℝ)) := by
        funext x
        by_cases hx : x i ∈ Ioc s t
        · rw [Set.indicator_of_mem (show x ∈ ((fun x => x i) ⁻¹' (Ioc s t)) from hx)]
          simp only [B,pind,hx,if_true]
        · rw [Set.indicator_of_not_mem (show x ∉ ((fun x => x i) ⁻¹' (Ioc s t)) from hx)]
          simp only [B,pind,hx,if_false]
      rw [he,integral_indicator ((measurable_pi_apply i) measurableSet_Ioc),integral_const]
      simp only [smul_eq_mul,mul_one,Measure.real]
      have req : μ ((fun x : S → ℝ => x i) ⁻¹' Ioc s t) = U₁ (Ioc s t) := by
        let R (j : S) : Set ℝ := if j = i then Ioc s t else Set.univ
        have hE : ((fun x : S → ℝ => x i) ⁻¹' Ioc s t) = Set.univ.pi R := by
          ext x
          simp only [mem_preimage,Set.mem_univ_pi]
          constructor
          · intro hx j
            by_cases hj : j = i
            · subst j
              simpa only [R,if_true] using hx
            · simp only [R,hj,if_false,Set.mem_univ]
          · intro hx
            simpa only [R,if_true] using hx i
        rw [hE,show μ = Measure.pi (fun _ : S => U₁) from rfl,Measure.pi_pi]
        rw [Finset.prod_eq_single i]
        · simp [R]
        · intro j _ hj
          simp [R,hj]
        · simp
      rw [Measure.restrict_apply_univ,req]
      have hle : U₁ (Ioc s t) ≤ volume (Ioc s t) := by
        exact Measure.restrict_le_self _ 
      have hf' : volume (Ioc s t) ≠ ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
      have hh := ENNReal.toReal_mono hf' hle
      rwa [Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr h)] at hh
    unfold gateEligibilityMean
    rw [← integral_sub (hf t) (hf s)]
    calc
      |∫ x, F t x - F s x ∂μ| ≤ ∫ x, |F t x - F s x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, ∑ i : S, B i x ∂μ := integral_mono ((hf t).sub (hf s)).abs
        (integrable_finset_sum _ (fun i _ => hb i)) hPoint
      _ = ∑ i : S, ∫ x, B i x ∂μ := integral_finset_sum _ (fun i _ => hb i)
      _ ≤ ∑ _i : S, (t-s) := Finset.sum_le_sum (fun i _ => hB i)
      _ = (S.card:ℝ)*(t-s) := by simp [Finset.card_univ,mul_sub]
  apply LipschitzWith.of_dist_le_mul
  intro t s
  rw [Real.dist_eq,Real.dist_eq]
  change |gateEligibilityMean S g T t - gateEligibilityMean S g T s| ≤ (S.card:ℝ) * |t-s|
  rcases le_total s t with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact hA h
  · rw [abs_sub_comm (gateEligibilityMean S g T t),abs_sub_comm t,
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact hA h

theorem physicalMarginalForcing_continuous (S : Finset Offer) (g : Graph) (e : Edge) :
    Continuous (physicalMarginalForcing S g e) := by
  unfold physicalMarginalForcing
  exact continuous_finset_sum _ (fun u _ => (gateEligibilityMean_lipschitz (S.erase u) g u).continuous)

/-- Exact derivative on the actual continuation clock interval. No
connectivity or weak independence assumption is made on the disabled
three-resource survival event appearing on the right. -/
theorem rawResourceMarginal_hasDerivAt (S : Finset Offer) (g : Graph)
    (hg : g.Nodup) (e : Edge) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (rawResourceMarginal S g e) (-physicalMarginalForcing S g e t) t := by
  let F := physicalMarginalForcing S g e
  have hC := physicalMarginalForcing_continuous S g e
  have h := intervalIntegral.integral_hasDerivAt_right
    (hC.intervalIntegrable 0 t) hC.stronglyMeasurable.stronglyMeasurableAtFilter hC.continuousAt
  have h' : HasDerivAt (fun u => pind (e ∈ g) - ∫ s in (0:ℝ)..u, F s) (-F t) t :=
    h.const_sub _
  apply h'.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht0 ht1] with u hu
  have hh := rawResourceMarginal_integral S g hg e (mem_Ioo.mp hu).2.le
  rw [intervalIntegral.integral_of_le (mem_Ioo.mp hu).1.le]
  have hi : (∫ s in Ioc 0 u, F s) =
      ∑ v ∈ S.filter (fun v => e ∈ v.edges),
        ∫ s in Ioc 0 u, gateEligibilityMean (S.erase v) g v s := by
    unfold F physicalMarginalForcing
    apply integral_finset_sum
    intro v _
    exact ((gateEligibilityMean_lipschitz (S.erase v) g v).continuous.intervalIntegrable 0 u).1
  rw [hi]
  linarith

end
end JSP960.TrueFourCycle
