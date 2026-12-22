module

public import TrueFourCycleEffectiveSignedOccupiedPerturbIntegral
public import TrueFourCycleEffectiveSignedPrefixOccupied
public import TrueFourCycleEffectiveSignedPrefixTwoArmOrdered
public import TrueFourCycleEffectivePhysicalAnchorFixedWord
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def effectiveSignedLeftTail (W : ℝ→EffectiveEucEnd I) (k : ℕ) (a b : ℝ) : Matrix I I ℝ :=
  effectiveArmTotal W false a b-effectiveArmHead W false (k+1) a b

set_option maxHeartbeats 4100000 in
theorem effective_signed_left_tail_occupied_difference
    (W W₀ : ℝ→EffectiveEucEnd I) (hW : Continuous W) (hW₀ : Continuous W₀)
    {C : ℝ} (hC : 0≤C) (hCap : ∀ t,‖W t‖≤C) (hCap₀ : ∀ t,‖W₀ t‖≤C) (k : ℕ)
    {S a b d κ p q : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤S)
    (hd : 0≤d) (hκ : 0≤κ)
    (M : Matrix I I ℝ) (hM : ∀ i j,0≤M i j)
    (hFlat : ∀ z : Fin (k+1)→ℝ, EffectiveOrderedMarkWindow z (k+1) a b →
      ∀ i j,|effectivePhaseWordProduct (fun t=>effectiveOperatorMatrix (W₀ t)) (k+1) z i j|≤d)
    (hFlatDiff : ∀ z : Fin (k+1)→ℝ, EffectiveOrderedMarkWindow z (k+1) a b →
      ∀ i j,|effectivePhaseWordProduct (fun t=>effectiveOperatorMatrix (W t)) (k+1) z i j-
        effectivePhaseWordProduct (fun t=>effectiveOperatorMatrix (W₀ t)) (k+1) z i j|≤κ*d)
    (hSuf : ∀ t∈Set.Icc a b,∀ j,columnAbs (effectiveArmTotal W false a t) j≤p)
    (hSufDiff : ∀ t∈Set.Icc a b,∀ j,
      columnAbs (effectiveArmTotal W false a t-effectiveArmTotal W₀ false a t) j≤q) :
    effectiveOccupiedAbs M (effectiveSignedLeftTail W k a b-effectiveSignedLeftTail W₀ k a b)≤
      (∑ i,∑ j,M i j)*d*((b-a)^(k+1)/((k+1).factorial:ℝ))*(κ*p+q) := by
  let A := effectivePhaseWordProduct (fun t=>effectiveOperatorMatrix (W t)) (k+1)
  let A₀ := effectivePhaseWordProduct (fun t=>effectiveOperatorMatrix (W₀ t)) (k+1)
  let U := fun z : Fin (k+1)→ℝ =>effectiveArmTotal W false a (z (Fin.last k))
  let U₀ := fun z : Fin (k+1)→ℝ =>effectiveArmTotal W₀ false a (z (Fin.last k))
  let ν := Measure.pi fun _ : Fin (k+1)=>volume.restrict (Icc (0:ℝ) S)
  let V := {x : Fin (k+1)→ℝ | EffectiveOrderedMarkWindow x (k+1) a b}
  let μ := ν.restrict V
  have hm : MeasurableSet V := effective_ordered_arm_window_measurable a b
  have hB : ∀ᵐ z ∂μ, (∀ i j,|A₀ z i j|≤d) ∧ (∀ i j,|A z i j-A₀ z i j|≤κ*d) ∧
      (∀ j,columnAbs (U z) j≤p) ∧ (∀ j,columnAbs (U z-U₀ z) j≤q) := by
    filter_upwards [ae_restrict_mem (μ:=ν) hm] with z hz
    have hz' : EffectiveOrderedMarkWindow z (k+1) a b := hz
    have hLast : z (Fin.last k)∈Set.Icc a b := by
      unfold EffectiveOrderedMarkWindow EffectiveOrderedMarkPrefix at hz'
      exact ⟨le_of_lt (hz'.2 _ (Fin.last k).isLt),le_of_lt (hz'.1.1 _ (Fin.last k).isLt)⟩
    exact ⟨hFlat z hz,hFlatDiff z hz,hSuf _ hLast,hSufDiff _ hLast⟩
  have hA : Continuous A := effective_phase_word_product_continuous _ (effective_operator_matrix_continuous.comp hW) _
  have hA₀ : Continuous A₀ := effective_phase_word_product_continuous _ (effective_operator_matrix_continuous.comp hW₀) _
  have hUW : Continuous (effectiveOrderedEvolution false a W) :=
    continuous_iff_continuousAt.mpr (fun t=>(effective_ordered_evolution_deriv false a W hW hC hCap t).continuousAt)
  have hUW₀ : Continuous (effectiveOrderedEvolution false a W₀) :=
    continuous_iff_continuousAt.mpr (fun t=>(effective_ordered_evolution_deriv false a W₀ hW₀ hC hCap₀ t).continuousAt)
  have hU : Continuous U := (effective_operator_matrix_continuous.comp hUW).comp (continuous_apply _)
  have hU₀ : Continuous U₀ := (effective_operator_matrix_continuous.comp hUW₀).comp (continuous_apply _)
  have hEntry (i j : I) : Continuous (fun M : Matrix I I ℝ => M i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have hInt (i j : I) : Integrable (fun x=>(A x*U x) i j) μ := by
    have hf : Measurable (fun x => (A x * U x) i j) := ((hEntry i j).comp (hA.mul hU)).measurable
    apply (integrable_const ((d+κ*d)*p)).mono' hf.aestronglyMeasurable
    filter_upwards [hB] with z hz
    have h₁ (i j : I) : |A z i j|≤d+κ*d := by
      rw [show A z i j=(A z i j-A₀ z i j)+A₀ z i j by ring]
      exact (abs_add_le _ _).trans ((add_le_add (hz.2.1 i j) (hz.1 i j)).trans_eq (add_comm _ _))
    simpa only [Real.norm_eq_abs] using effective_product_flat_entry_col (A z) (U z)
      (by positivity) h₁ hz.2.2.1 i j
  have hInt₀ (i j : I) : Integrable (fun x=>(A₀ x*U₀ x) i j) μ := by
    have hf : Measurable (fun x => (A₀ x * U₀ x) i j) := ((hEntry i j).comp (hA₀.mul hU₀)).measurable
    apply (integrable_const (d*(p+q))).mono' hf.aestronglyMeasurable
    filter_upwards [hB] with z hz
    have h₁ (j : I) : columnAbs (U₀ z) j≤p+q := by
      rw [show U₀ z=U z-(U z-U₀ z) by abel]
      exact (effective_column_abs_sub_le _ _ j).trans (add_le_add (hz.2.2.1 j) (hz.2.2.2 j))
    simpa only [Real.norm_eq_abs] using effective_product_flat_entry_col (A₀ z) (U₀ z) hd hz.1 h₁ i j
  have hRewrite (i j : I) :
      |(effectiveSignedLeftTail W k a b-effectiveSignedLeftTail W₀ k a b) i j|=
        |effectiveEntryIntegral μ (fun x=>A x*U x-A₀ x*U₀ x) i j| := by
    unfold effectiveSignedLeftTail
    rw [Matrix.sub_apply,effective_arm_total_sub_head W,effective_arm_total_sub_head W₀,
      effective_evolution_left_tail_payload W hW hC hCap k ha hab hb,
      effective_evolution_left_tail_payload W₀ hW₀ hC hCap₀ k ha hab hb,
      effective_ordered_payload_as_restricted,effective_ordered_payload_as_restricted,←mul_sub]
    change |(-1:ℝ)^(k+1)*((∫ x,(A x*U x) i j ∂μ)-(∫ x,(A₀ x*U₀ x) i j ∂μ))|=_
    rw [←integral_sub (hInt i j) (hInt₀ i j),abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    rfl
  unfold effectiveOccupiedAbs
  simp_rw [hRewrite]
  have H := effective_occupied_flat_word_difference_integrated μ M hM A A₀ U U₀
    (fun _=>p) (fun _=>q) hd hκ hB (fun i j=>(hInt i j).sub (hInt₀ i j)) (integrable_const _)
  have hMass : μ.real Set.univ=(b-a)^(k+1)/((k+1).factorial:ℝ) :=
    effective_ordered_restricted_mass (k+1) ha hab hb
  unfold effectiveOccupiedAbs at H
  rw [integral_const,smul_eq_mul,hMass] at H
  exact H.trans_eq (by ring)

#print axioms effective_signed_left_tail_occupied_difference
end
end JSP960.TrueFourCycle
