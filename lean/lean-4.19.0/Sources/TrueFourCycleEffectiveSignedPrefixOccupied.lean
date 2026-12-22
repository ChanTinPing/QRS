module

public import TrueFourCycleEffectiveSignedPrefixFactor
public import TrueFourCycleEffectiveOccupiedClosureIntegral
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset
open scoped BigOperators Interval
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem effective_phase_word_product_list (W : ℝ→Matrix I I ℝ)
    (k : ℕ) (z : Fin k→ℝ) :
    effectivePhaseWordProduct W k z = ((List.ofFn z).map W).prod := by
  induction k with
  | zero => simp [effectivePhaseWordProduct]
  | succ k ih =>
    rw [List.ofFn_succ, List.map_cons,List.prod_cons,effectivePhaseWordProduct,ih]

theorem effective_ordered_payload_as_restricted {k : ℕ} (S a b : ℝ) (f : (Fin k→ℝ)→ℝ) :
    effectiveOrderedPayload (fun _ : Fin k=>volume.restrict (Icc (0:ℝ) S)) a b f =
      ∫ x,f x ∂((Measure.pi fun _ : Fin k=>volume.restrict (Icc (0:ℝ) S)).restrict
        {x | EffectiveOrderedMarkWindow x k a b}) := by
  unfold effectiveOrderedPayload
  rw [← integral_indicator (effective_ordered_arm_window_measurable a b)]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : x ∈ {x | EffectiveOrderedMarkWindow x k a b}
  · exact (ite_eq_left hx).trans (Set.indicator_of_mem hx _).symm
  · exact (ite_eq_right hx).trans (Set.indicator_of_notMem hx _).symm

theorem effective_ordered_restricted_mass (k : ℕ) {S a b : ℝ}
    (ha : 0≤a) (hab : a≤b) (hb : b≤S) :
    (((Measure.pi fun _ : Fin k=>volume.restrict (Icc (0:ℝ) S)).restrict
      {x | EffectiveOrderedMarkWindow x k a b}).real Set.univ) = (b-a)^k/(k.factorial:ℝ) := by
  have h := effective_ordered_payload_as_restricted (k:=k) S a b (fun _=>1)
  rw [integral_const,smul_eq_mul,mul_one] at h
  rw [←h]
  exact (show effectiveOrderedPayload _ _ _ (fun _=>1) =
     effectiveOrderedArmMass (fun _ : Fin k=>volume.restrict (Icc (0:ℝ) S))
       (fun _ _=>(1:ℝ)) a b from by simp [effectiveOrderedPayload,effectiveOrderedArmMass]).trans
       (effective_ordered_phase_volume k ha hab hb)

theorem effective_signed_prefix_occupied
    (F : ℝ→EffectiveEucEnd I) (hF : Continuous F)
    {C : ℝ} (hC : 0≤C) (hFb : ∀ t, ‖F t‖≤C) (k : ℕ)
    {S a b d P : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤S)
    (hd : 0≤d) (M : Matrix I I ℝ) (hM : ∀ i j,0≤M i j)
    (hFlat : ∀ ts : List ℝ, ts.length=k+1 → ∀ i j,
      |(ts.map (fun t=>effectiveOperatorMatrix (F t))).prod i j|≤d)
    (hP : ∀ t∈Icc a b,∀ j,columnAbs (effectiveOperatorMatrix (effectiveOrderedEvolution false a F t)) j≤P) :
    let E := effectiveOrderedEvolution false a F
    let R := effectiveOperatorMatrix (E b -
      ∑ l ∈ Finset.range (k+1), orderedLinkDyson false a F (fun _=>E a) l b)
    (∑ i,∑ j,M i j * |R i j|) ≤ (∑ i,∑ j,M i j)*d*(((b-a)^(k+1)/((k+1).factorial:ℝ))*P) := by
  dsimp only
  let E := effectiveOrderedEvolution false a F
  let W := fun t=>effectiveOperatorMatrix (F t)
  let A := effectivePhaseWordProduct W (k+1)
  let B := fun z : Fin (k+1)→ℝ=>effectiveOperatorMatrix (E (z (Fin.last k)))
  let ν := Measure.pi fun _ : Fin (k+1)=>volume.restrict (Icc (0:ℝ) S)
  let U := {x : Fin (k+1)→ℝ | EffectiveOrderedMarkWindow x (k+1) a b}
  let μ := ν.restrict U
  have hm : MeasurableSet U := effective_ordered_arm_window_measurable a b
  have hRewrite (i j : I) : |effectiveOperatorMatrix (E b -
      ∑ l ∈ Finset.range (k+1), orderedLinkDyson false a F (fun _=>E a) l b) i j| =
        |effectiveEntryIntegral μ (fun x=>A x*B x) i j| := by
    rw [effective_evolution_left_tail_payload F hF hC hFb k ha hab hb,
      effective_ordered_payload_as_restricted,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    rfl
  change (∑ i,∑ j,M i j * |effectiveOperatorMatrix (E b -
    ∑ l ∈ Finset.range (k+1), orderedLinkDyson false a F (fun _=>E a) l b) i j|) ≤ _
  simp_rw [hRewrite]
  have hBound : ∀ᵐ x ∂μ, (∀ i j,|A x i j|≤d) ∧ ∀ j,columnAbs (B x) j≤P := by
    filter_upwards [ae_restrict_mem (μ:=ν) hm] with x hx
    refine ⟨fun i j=>?_,fun j=>?_⟩
    · rw [show A x = ((List.ofFn x).map W).prod from effective_phase_word_product_list W _ x]
      exact hFlat _ List.length_ofFn i j
    · have hx' : EffectiveOrderedMarkWindow x (k+1) a b := hx
      unfold EffectiveOrderedMarkWindow EffectiveOrderedMarkPrefix at hx'
      exact hP _ ⟨le_of_lt (hx'.2 _ (Fin.last k).isLt), le_of_lt (hx'.1.1 _ (Fin.last k).isLt)⟩ j
  have hInt (i j : I) : Integrable (fun x=>(A x*B x) i j) μ := by
    have hE : Continuous E := continuous_iff_continuousAt.mpr fun t=>
      (effective_ordered_evolution_deriv false a F hF hC hFb t).continuousAt
    have hA : Continuous A := effective_phase_word_product_continuous _ (effective_operator_matrix_continuous.comp hF) _
    have hB : Continuous B := (effective_operator_matrix_continuous.comp hE).comp (continuous_apply _)
    have hf : Continuous (fun x => (A x * B x) i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp (hA.mul hB))
    apply (integrable_const (d*P)).mono' hf.measurable.aestronglyMeasurable
    exact hBound.mono fun x hx => by
      simpa [Real.norm_eq_abs] using effective_product_flat_entry_col (A x) (B x) hd hx.1 hx.2 i j
  have hout := effective_occupied_word_against_signed_integral μ M A B (fun _=>P)
      hd hM (integrable_const _) hInt hBound
  rw [integral_const,smul_eq_mul] at hout
  rw [show μ.real Set.univ = (b-a)^(k+1)/((k+1).factorial:ℝ) from
    effective_ordered_restricted_mass (k+1) ha hab hb] at hout
  exact hout

#print axioms effective_signed_prefix_occupied
end
end JSP960.TrueFourCycle

