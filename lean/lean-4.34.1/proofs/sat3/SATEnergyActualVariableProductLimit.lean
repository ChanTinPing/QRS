module

public import SATEnergyActualStreamOnwardLimit
public import SATEnergyConditionedPerturbedLimit
@[expose] public section

/-! One actual variable centre in a fixed-radius induction. If opposite
continuations converge on the genuine incoming edge law, a product
over all the variable's other physical ports converges even without
assuming its outgoing colours are independent. The subsequent
conditioning is on this same physical root world. -/
noncomputable section
open scoped Classical ENNReal BigOperators Topology
open MeasureTheory Finset Filter
namespace Response.SATModel.EnergyBridge

def trueVariableProduct (F : SignedLiteralStream→(Set.Icc (0:ℝ) 1)) (w : RootVariableWorld×ℕ) : ℝ :=
  ∏ j ∈ (univ : Finset (Fin (actualVariableDegree w.1))).filter (fun j=>j.val≠w.2),
    (F (actualVariableNamedStream (w.1,j.val))).val

theorem trueVariableProduct_measurable {F : SignedLiteralStream→(Set.Icc (0:ℝ) 1)} (hF : Measurable F) :
    Measurable (trueVariableProduct F) := by
  let V : (RootVariableWorld×ℕ)×ℕ→ℝ := fun w =>
    ∏ j ∈ (univ : Finset (Fin w.2)),if j.val=w.1.2 then 1
      else (F (actualVariableNamedStream (w.1.1,j.val))).val
  have hV : Measurable V := by
    apply measurable_from_prod_countable_left
    intro n
    change Measurable (fun w : RootVariableWorld×ℕ =>
      ∏ j : Fin n,if j.val=w.2 then 1 else (F (actualVariableNamedStream (w.1,j.val))).val)
    apply Finset.measurable_prod
    intro j _
    refine Measurable.ite (measurable_const.eq measurable_snd).setOf measurable_const ?_
    exact measurable_subtypeVal.comp (hF.comp (actualVariableNamedStream_measurable.comp
      (measurable_fst.prodMk measurable_const)))
  have hW : Measurable (fun w : RootVariableWorld×ℕ => (w,actualVariableDegree w.1)) :=
    measurable_id.prodMk (actualVariableDegree_measurable.comp measurable_fst)
  have he : trueVariableProduct F=V ∘ (fun w=> (w,actualVariableDegree w.1)) := by
    funext w
    simp only [trueVariableProduct,V,Function.comp_apply]
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl (fun j _=>?_ )
    by_cases h : j.val=w.2 <;> simp [h]
  rw [he]
  exact hV.comp hW

theorem trueVariableProduct_unit (F : SignedLiteralStream→(Set.Icc (0:ℝ) 1)) (w : RootVariableWorld×ℕ) :
    trueVariableProduct F w∈Set.Icc 0 1 :=
  ⟨prod_nonneg (fun _ _=>(F _).property.1),
   prod_le_one₀ (fun _ _=>(F _).property.1) (fun _ _=>(F _).property.2)⟩

theorem eLpNorm_real_one_as_lintegral (μ : Measure (RootVariableWorld×ℕ))
    (F : RootVariableWorld×ℕ→ℝ) :
    Measurable F → eLpNorm F 1 μ=∫⁻ x,ENNReal.ofReal |F x| ∂μ := by
  intro hF
  rw [eLpNorm_one_eq_lintegral_eNorm hF.aestronglyMeasurable]
  simp only [← ofReal_norm,Real.norm_eq_abs]

theorem trueVariableProduct_L1 (F : ℕ→SignedLiteralStream→(Set.Icc (0:ℝ) 1))
    (G : SignedLiteralStream→(Set.Icc (0:ℝ) 1)) (hF : ∀ n,Measurable (F n)) (hG : Measurable G)
    (hLim : Tendsto (fun n=>∫⁻ p,ENNReal.ofReal |(F n (actualClauseNamedStream p)).val-
      (G (actualClauseNamedStream p)).val| ∂actualClauseNamedWorldLaw) atTop (𝓝 0)) :
    Tendsto (fun n=>eLpNorm (trueVariableProduct (F n)-trueVariableProduct G) 1 actualVariableNamedWorldLaw)
      atTop (𝓝 0) := by
  let E : ℕ → SignedLiteralStream → ℝ≥0∞ := fun n z=>ENNReal.ofReal |(F n z).val-(G z).val|
  have hE (n : ℕ) : Measurable (E n) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp ((measurable_subtypeVal.comp (hF n)).sub
      (measurable_subtypeVal.comp hG)))
  have h1 (n : ℕ) (z : SignedLiteralStream) : E n z≤1 := by
    apply ENNReal.ofReal_le_one.mpr
    exact abs_le.mpr ⟨by linarith [(F n z).property.1,(G z).property.2],
      by linarith [(F n z).property.2,(G z).property.1]⟩
  have hU := actualVariableOnward_small E hE h1 hLim
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hU _ hε] with n hn
  refine le_trans ?_ hn
  rw [eLpNorm_real_one_as_lintegral _ _ ((trueVariableProduct_measurable (hF n)).sub (trueVariableProduct_measurable hG))]
  apply lintegral_mono
  intro w
  let s := (univ : Finset (Fin (actualVariableDegree w.1))).filter (fun j=>j.val≠w.2)
  let a := fun i : Fin (actualVariableDegree w.1)=>(F n (actualVariableNamedStream (w.1,i.val))).val
  let b := fun i : Fin (actualVariableDegree w.1)=>(G (actualVariableNamedStream (w.1,i.val))).val
  have h := unit_product_sub_le_abs_sum s a b
    (fun i=>(F n (actualVariableNamedStream (w.1,i.val))).property)
    (fun i=>(G (actualVariableNamedStream (w.1,i.val))).property)
  change ENNReal.ofReal |(∏ i∈s,a i)-(∏ i∈s,b i)|≤∑ i∈s,ENNReal.ofReal |a i-b i|
  exact (ENNReal.ofReal_le_ofReal h).trans_eq
    (ENNReal.ofReal_sum_of_nonneg (fun i _=>abs_nonneg _))

theorem actualVariableProduct_conditional_limit (F : ℕ→SignedLiteralStream→(Set.Icc (0:ℝ) 1))
    (G : SignedLiteralStream→(Set.Icc (0:ℝ) 1)) (hF : ∀ n,Measurable (F n)) (hG : Measurable G)
    (hLim : Tendsto (fun n=>∫⁻ p,ENNReal.ofReal |(F n (actualClauseNamedStream p)).val-
      (G (actualClauseNamedStream p)).val| ∂actualClauseNamedWorldLaw) atTop (𝓝 0)) :
    Tendsto (fun n=>eLpNorm
      (actualVariableNamedWorldLaw[trueVariableProduct (F n) |
          (inferInstance : MeasurableSpace (SignedLiteralEdgeReport n)).comap (atPortLabel ∘ actualVariableNamedRead n)] -
       actualVariableNamedWorldLaw[trueVariableProduct G |
          (inferInstance : MeasurableSpace ((n : ℕ)→SignedLiteralEdgeReport n)).comap
            (fun p n=>atPortLabel (actualVariableNamedRead n p))]) 1 actualVariableNamedWorldLaw)
      atTop (𝓝 0) := by
  let read := fun n=>atPortLabel ∘ actualVariableNamedRead n
  have hR (n : ℕ) : Measurable (read n) := (measurable_of_countable atPortLabel).comp (actualVariableNamedRead_measurable n)
  have hNest : ∀ i j,i≤j→∃ p : SignedLiteralEdgeReport j→SignedLiteralEdgeReport i,read i=p∘read j :=
    fun i j h=>⟨projectSignedReport h,actualVariableLabel_nested i j h⟩
  let A := countableReadFiltration read hR hNest
  have hI (P : SignedLiteralStream→(Set.Icc (0:ℝ) 1)) (hP : Measurable P) :
      Integrable (trueVariableProduct P) actualVariableNamedWorldLaw :=
    (integrable_const (1:ℝ)).mono' (trueVariableProduct_measurable hP).aestronglyMeasurable
      (Eventually.of_forall fun p=>by
        have h : 0 ≤ trueVariableProduct P p ∧ trueVariableProduct P p ≤ 1 := trueVariableProduct_unit P p
        rw [Real.norm_eq_abs,abs_of_nonneg h.1]
        exact h.2)
  change Tendsto (fun n=>eLpNorm (actualVariableNamedWorldLaw[trueVariableProduct (F n)|A n] -
    actualVariableNamedWorldLaw[trueVariableProduct G |
      (inferInstance : MeasurableSpace ((n : ℕ)→SignedLiteralEdgeReport n)).comap (fun p n=>read n p)])
    1 actualVariableNamedWorldLaw) atTop (𝓝 0)
  rw [← countableReadFiltration_full read hR hNest]
  exact nested_condExp_perturbed_limit actualVariableNamedWorldLaw A
    (fun n=>trueVariableProduct (F n)) (trueVariableProduct G)
    (fun n=>hI _ (hF n)) (hI _ hG) (trueVariableProduct_L1 F G hF hG hLim)

#print axioms trueVariableProduct_L1
#print axioms actualVariableProduct_conditional_limit
end Response.SATModel.EnergyBridge
