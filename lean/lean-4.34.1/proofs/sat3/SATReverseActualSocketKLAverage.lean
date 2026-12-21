module

public import SATReverseActualSocketKL
@[expose] public section

/-! Upper bounds for the true complete-record KL summed against the
genuine socket law. This is the one-step input for a fixed-window
scan; it does not specify how the scan composes those kernels. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory Topology
open MeasureTheory Set Filter InformationTheory ProbabilityTheory Response.ER
open Response.SATModel Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

abbrev VariableLabel (n : ℕ) := BareShape n×Bool
abbrev ClauseLabel (n : ℕ) := (BareShape n×BareShape n)×Bool

def actualVariableSocketKL (n : ℕ) : ℝ≥0∞ :=
  ∑' a : VariableLabel n, ∑' b : ClauseLabel n,
    physicalEdgeJoint (variableLabelCell n a ×ˢ clauseLabelCell n b) *
      klDiv ((actualFixedEdgeJoint n a b).map Prod.fst) (variableFixedCavity n a)

def actualClauseSocketKL (n : ℕ) : ℝ≥0∞ :=
  ∑' b : ClauseLabel n, ∑' a : VariableLabel n,
    physicalEdgeJoint (variableLabelCell n a ×ˢ clauseLabelCell n b) *
      klDiv ((actualFixedEdgeJoint n a b).map Prod.snd) (clauseFixedCavity n b)

theorem reportCell_mass_sum {A J : Type*} [MeasurableSpace A] [MeasurableSpace J]
    [Countable J] [MeasurableSingletonClass J] (μ : Measure A) [IsProbabilityMeasure μ]
    {r : A→J} (hr : Measurable r) : (∑' j,μ (r ⁻¹' {j}))=1 := by
  let _ : IsProbabilityMeasure (μ.map r) :=
    (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance
  simp_rw [← Measure.map_apply hr (measurableSet_singleton _)]
  rw [countableMass_sum,measure_univ]

def cellPay {A J : Type*} [MeasurableSpace A] (μ : Measure A) (r : A→J)
    (b f : A→ℝ) (j : J) : ℝ≥0∞ :=
  μ (r ⁻¹' {j}) * ENNReal.ofReal (∫ z,b z ∂reportCavity μ r j) *
    (∫⁻ p,ENNReal.ofReal (cavityPairCharge b f p)
      ∂(reportCavity μ r j).prod (reportCavity μ r j))

theorem cavityPairCharge_ofReal {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] {b f : A→ℝ} (hb : Measurable b) (hf : Measurable f)
    (h0 : ∀ a,0≤b a) (h8 : Integrable (fun a=>(b a)^8) μ) (h01 : ∀ a,f a∈Icc 0 1) :
    ENNReal.ofReal (∫ p,cavityPairCharge b f p ∂μ.prod μ)=
      ∫⁻ p,ENNReal.ofReal (cavityPairCharge b f p) ∂μ.prod μ := by
  let g := cavityPairCharge b f
  have hm : Measurable g :=
    (((hb.comp measurable_fst).max (hb.comp measurable_snd)).pow_const 8).mul
      ((continuous_abs.measurable.comp ((hf.comp measurable_fst).sub
        (hf.comp measurable_snd))).pow_const 2)
  have g0 (p : A×A) : 0≤g p :=
    mul_nonneg (pow_nonneg ((h0 p.1).trans (le_max_left _ _)) _) (sq_nonneg _)
  have hB : Integrable (fun p : A×A=>(b p.1)^8+(b p.2)^8) (μ.prod μ) :=
    (h8.comp_fst μ).add (h8.comp_snd μ)
  have hi : Integrable g (μ.prod μ) := by
    refine hB.mono' hm.aestronglyMeasurable (.of_forall fun p=>?_ )
    rw [Real.norm_of_nonneg (g0 p)]
    have hg (u : A×A) : |f u.1-f u.2|≤1 := (fixedScalarGap_range h01 u).2
    change (max (b p.1) (b p.2))^8 * |f p.1-f p.2|^2≤(b p.1)^8+(b p.2)^8
    refine (mul_le_of_le_one_right
      (pow_nonneg ((h0 p.1).trans (le_max_left _ _)) _) (pow_le_one₀ (abs_nonneg _) (hg p))).trans ?_
    rcases le_total (b p.1) (b p.2) with h|h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (pow_nonneg (h0 p.1) _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (pow_nonneg (h0 p.2) _)
  exact ofReal_integral_eq_lintegral_ofReal hi (.of_forall g0)

def variableFieldInv : VariableRecord→ℝ := fieldInverse ∘ interiorized variableFieldVal
def clauseFieldInv : ClauseRecord→ℝ := fieldInverse ∘ interiorized clauseFieldVal
def variableFieldLive (p : VariableRecord) : ℝ := (interiorized variableFieldVal p).val
def clauseFieldLive (p : ClauseRecord) : ℝ := (interiorized clauseFieldVal p).val

theorem actualVariableSocketKL_le (n : ℕ) :
    actualVariableSocketKL n ≤ 4*∑' a,
      cellPay variableCavityRecordLaw (literalVariableLabel n) variableFieldInv variableFieldLive a := by
  unfold actualVariableSocketKL
  let v := fun a=>cellPay variableCavityRecordLaw (literalVariableLabel n) variableFieldInv variableFieldLive a
  let q := fun b=>clauseCavityRecordLaw (clauseLabelCell n b)
  have hQ : (∑' b,q b)=1 := reportCell_mass_sum _ (literalClauseLabel_measurable n)
  change _≤4*∑' a,v a
  rw [← ENNReal.tsum_mul_left]
  apply (_root_.tsum_le_tsum (α := ENNReal))
  intro a
  dsimp only
  rw [← mul_one (4*v a),← hQ,← ENNReal.tsum_mul_left]
  apply (_root_.tsum_le_tsum (α := ENNReal))
  intro b
  dsimp only
  by_cases h : ¬(a.2=true ∧ b.2=true) ∧
      variableCavityRecordLaw (variableLabelCell n a)≠0 ∧ clauseCavityRecordLaw (clauseLabelCell n b)≠0
  · let ξ := variableFixedCavity n a
    let _ : IsProbabilityMeasure ξ := cond_isProbabilityMeasure h.2.1
    have hx := interiorized_measurable variableFieldVal_measurable
    have hb : Measurable variableFieldInv := fieldInverse_measurable.comp hx
    have hf : Measurable variableFieldLive := measurable_subtypeVal.comp hx
    have h8 : Integrable (fun p=>(variableFieldInv p)^8) ξ :=
      reportCavity_integrable variableCavityRecordLaw (variableInterior_moment 8) a
    have hP := cavityPairCharge_ofReal ξ hb hf (fun z=>fieldInverse_nonneg _) h8
      (fun z=>⟨(interiorized variableFieldVal z).property.1,(interiorized variableFieldVal z).property.2.le⟩)
    have hK := actual_variable_fixed_charge n a b h.1 h.2.1 h.2.2
    dsimp only at hK
    rw [physicalLabel_rectangle_mass_left n a b h.1 h.2.1 h.2.2, mul_assoc]
    refine (mul_le_mul_right hK _).trans_eq ?_
    dsimp only [v,cellPay,q]
    have h0 : 0≤∫ z,variableFieldInv z ∂ξ := integral_nonneg fun z=>fieldInverse_nonneg _
    have h1 : 0≤∫ p,cavityPairCharge variableFieldInv variableFieldLive p ∂ξ.prod ξ :=
      integral_nonneg fun p=>mul_nonneg (pow_nonneg
        ((fieldInverse_nonneg (interiorized variableFieldVal p.1)).trans (le_max_left _ _)) _) (sq_nonneg _)
    let H := ∫ z,variableFieldInv z ∂ξ
    let W := ∫ p,cavityPairCharge variableFieldInv variableFieldLive p ∂ξ.prod ξ
    let E := ∫⁻ p,ENNReal.ofReal (cavityPairCharge variableFieldInv variableFieldLive p) ∂ξ.prod ξ
    let α := variableCavityRecordLaw (variableLabelCell n a)
    let β := clauseCavityRecordLaw (clauseLabelCell n b)
    change α*β*ENNReal.ofReal (4*H*W)=4*(α*ENNReal.ofReal H*E)*β
    rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0:ℝ)≤4) h0),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4),show ENNReal.ofReal W=E from hP]
    norm_num
    ac_rfl
  · have hD : (a.2=true ∧ b.2=true) ∨ variableCavityRecordLaw (variableLabelCell n a)=0 ∨
        clauseCavityRecordLaw (clauseLabelCell n b)=0 := by
      by_contra hh
      apply h
      exact ⟨(fun h' => hh (Or.inl h')),(fun h' => hh (Or.inr (Or.inl h'))),
        (fun h' => hh (Or.inr (Or.inr h')))⟩
    rw [physicalLabel_rectangle_dead n a b hD,zero_mul]
    exact bot_le

theorem actualClauseSocketKL_le (n : ℕ) :
    actualClauseSocketKL n ≤ 4*∑' b,
      cellPay clauseCavityRecordLaw (literalClauseLabel n) clauseFieldInv clauseFieldLive b := by
  unfold actualClauseSocketKL
  let v := fun b=>cellPay clauseCavityRecordLaw (literalClauseLabel n) clauseFieldInv clauseFieldLive b
  let q := fun a=>variableCavityRecordLaw (variableLabelCell n a)
  have hQ : (∑' a,q a)=1 := reportCell_mass_sum _ (literalVariableLabel_measurable n)
  change _≤4*∑' b,v b
  rw [← ENNReal.tsum_mul_left]
  apply (_root_.tsum_le_tsum (α := ENNReal))
  intro b
  dsimp only
  rw [← mul_one (4*v b),← hQ,← ENNReal.tsum_mul_left]
  apply (_root_.tsum_le_tsum (α := ENNReal))
  intro a
  dsimp only
  by_cases h : ¬(a.2=true ∧ b.2=true) ∧
      variableCavityRecordLaw (variableLabelCell n a)≠0 ∧ clauseCavityRecordLaw (clauseLabelCell n b)≠0
  · let ξ := clauseFixedCavity n b
    let _ : IsProbabilityMeasure ξ := cond_isProbabilityMeasure h.2.2
    have hx := interiorized_measurable clauseFieldVal_measurable
    have hb : Measurable clauseFieldInv := fieldInverse_measurable.comp hx
    have hf : Measurable clauseFieldLive := measurable_subtypeVal.comp hx
    have h8 : Integrable (fun p=>(clauseFieldInv p)^8) ξ :=
      reportCavity_integrable clauseCavityRecordLaw (clauseInterior_moment 8) b
    have hP := cavityPairCharge_ofReal ξ hb hf (fun z=>fieldInverse_nonneg _) h8
      (fun z=>⟨(interiorized clauseFieldVal z).property.1,(interiorized clauseFieldVal z).property.2.le⟩)
    have hK := actual_clause_fixed_charge n a b h.1 h.2.1 h.2.2
    dsimp only at hK
    rw [physicalLabel_rectangle_mass_right n a b h.1 h.2.1 h.2.2,mul_assoc]
    refine (mul_le_mul_right hK _).trans_eq ?_
    dsimp only [v,cellPay,q]
    have h0 : 0≤∫ z,clauseFieldInv z ∂ξ := integral_nonneg fun z=>fieldInverse_nonneg _
    have h1 : 0≤∫ p,cavityPairCharge clauseFieldInv clauseFieldLive p ∂ξ.prod ξ :=
      integral_nonneg fun p=>mul_nonneg (pow_nonneg
        ((fieldInverse_nonneg (interiorized clauseFieldVal p.1)).trans (le_max_left _ _)) _) (sq_nonneg _)
    let H := ∫ z,clauseFieldInv z ∂ξ
    let W := ∫ p,cavityPairCharge clauseFieldInv clauseFieldLive p ∂ξ.prod ξ
    let E := ∫⁻ p,ENNReal.ofReal (cavityPairCharge clauseFieldInv clauseFieldLive p) ∂ξ.prod ξ
    let α := variableCavityRecordLaw (variableLabelCell n a)
    let β := clauseCavityRecordLaw (clauseLabelCell n b)
    change α*β*ENNReal.ofReal (4*H*W)=4*(β*ENNReal.ofReal H*E)*α
    rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0:ℝ)≤4) h0),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4),show ENNReal.ofReal W=E from hP]
    norm_num
    ac_rfl
  · have hD : (a.2=true ∧ b.2=true) ∨ variableCavityRecordLaw (variableLabelCell n a)=0 ∨
        clauseCavityRecordLaw (clauseLabelCell n b)=0 := by
      by_contra hh
      apply h
      exact ⟨(fun h' => hh (Or.inl h')),(fun h' => hh (Or.inr (Or.inl h'))),
        (fun h' => hh (Or.inr (Or.inr h')))⟩
    rw [physicalLabel_rectangle_dead n a b hD,zero_mul]
    exact bot_le

#print axioms actualVariableSocketKL_le
#print axioms actualClauseSocketKL_le
end Response.SATModel.ReverseReport

