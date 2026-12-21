module

public import SATEnergyActualVariableProductLimit
@[expose] public section

/-! On a genuine clause, the two children after entering the clause need not
carry the same test. Bound the product telescopically before conditioning;
the two appearances of each incoming port in the averaged error are counted
in the original clause world. -/
noncomputable section
open scoped Classical ENNReal BigOperators Topology
open MeasureTheory Finset Filter
namespace Response.SATModel.EnergyBridge

private theorem clauseProductOnward_exact {f : SignedClauseWorld×ℕ→ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p,addressedOnward (fun _ : SignedClauseWorld=>3) f p ∂actualClauseNamedWorldLaw)=
      2*(∫⁻ p,f p ∂actualClauseNamedWorldLaw) := by
  let m := ENNReal.ofReal Boundary.density • actualClauseSignedWordBase
  let L : SignedClauseWorld→ℕ := fun _=>3
  have hL : Measurable L := measurable_const
  have hA : Measurable (addressedErrors L f) :=
    Finset.measurable_sum (univ : Finset (Fin 3)) (fun i _=>hf.comp (measurable_id.prodMk measurable_const))
  change (∫⁻ p,addressedOnward L f p ∂namedPhysicalPorts m L)=2*(∫⁻ p,f p ∂namedPhysicalPorts m L)
  rw [lintegral_namedPhysicalPorts m hL (addressedOnward_measurable hL hf),
    lintegral_namedPhysicalPorts m hL hf]
  simp_rw [addressedOnward_count]
  change (∫⁻ w,2*addressedErrors L f w ∂m)=2*(∫⁻ w,addressedErrors L f w ∂m)
  exact lintegral_const_mul _ hA

private theorem clauseProductOnward_small (E : ℕ→SignedLiteralStream→ℝ≥0∞)
    (hE : ∀ n,Measurable (E n))
    (hLim : Tendsto (fun n=>∫⁻ w,E n (actualVariableNamedStream w) ∂actualVariableNamedWorldLaw) atTop (𝓝 0)) :
    Tendsto (fun n=>∫⁻ p,addressedOnward (fun _ : SignedClauseWorld=>3)
      (E n ∘ actualClauseNamedStream) p ∂actualClauseNamedWorldLaw) atTop (𝓝 0) := by
  have hEq (n : ℕ) : (∫⁻ w,E n (actualClauseNamedStream w) ∂actualClauseNamedWorldLaw) =
      ∫⁻ w,E n (actualVariableNamedStream w) ∂actualVariableNamedWorldLaw := by
    rw [← lintegral_map (hE n) actualClauseNamedStream_measurable,
      ← lintegral_map (hE n) actualVariableNamedStream_measurable,actualNamedWorld_shared_stream]
  have hh (n : ℕ) : (∫⁻ p,addressedOnward (fun _ : SignedClauseWorld=>3)
      (E n ∘ actualClauseNamedStream) p ∂actualClauseNamedWorldLaw) =
      2*(∫⁻ w,E n (actualVariableNamedStream w) ∂actualVariableNamedWorldLaw) := by
    rw [clauseProductOnward_exact ((hE n).comp actualClauseNamedStream_measurable)]
    exact congrArg (fun a : ℝ≥0∞=>2*a) (hEq n)
  simp_rw [hh]
  simpa only [mul_zero] using (ENNReal.Tendsto.const_mul (a:=2) hLim (by simp))

def trueClauseProduct (F : Fin 3 → SignedLiteralStream → Set.Icc (0:ℝ) 1) (w : SignedClauseWorld×ℕ) : ℝ :=
  ∏ j ∈ (univ : Finset (Fin 3)).filter (fun j => j.val ≠ w.2),
    (F j (actualClauseNamedStream (w.1,j.val))).val

theorem trueClauseProduct_measurable {F : Fin 3 → SignedLiteralStream → Set.Icc (0:ℝ) 1}
    (hF : ∀ j, Measurable (F j)) : Measurable (trueClauseProduct F) := by
  unfold trueClauseProduct
  simp only [Finset.prod_filter]
  refine Finset.measurable_prod _ (fun j _ => ?_)
  exact Measurable.ite (measurable_const.eq measurable_snd).not.setOf
    (measurable_subtypeVal.comp ((hF j).comp
      (actualClauseNamedStream_measurable.comp (measurable_fst.prodMk measurable_const)))) measurable_const

theorem trueClauseProduct_unit (F : Fin 3 → SignedLiteralStream → Set.Icc (0:ℝ) 1)
    (w : SignedClauseWorld×ℕ) : trueClauseProduct F w ∈ Set.Icc (0:ℝ) 1 :=
  ⟨prod_nonneg (fun i _ => (F i _).property.1),
   prod_le_one₀ (fun i _ => (F i _).property.1) (fun i _ => (F i _).property.2)⟩
 
theorem trueClauseProduct_L1
    (F : ℕ→Fin 3→SignedLiteralStream→(Set.Icc (0:ℝ) 1)) (G : Fin 3→SignedLiteralStream→(Set.Icc (0:ℝ) 1))
    (hF : ∀ n j,Measurable (F n j)) (hG : ∀ j,Measurable (G j))
    (hLim : ∀ j,Tendsto (fun n=>∫⁻ w,ENNReal.ofReal
      |(F n j (actualVariableNamedStream w)).val-(G j (actualVariableNamedStream w)).val|
      ∂actualVariableNamedWorldLaw) atTop (𝓝 0)) :
    Tendsto (fun n=>eLpNorm (trueClauseProduct (F n)-trueClauseProduct G) 1 actualClauseNamedWorldLaw)
      atTop (𝓝 0) := by
  let E := fun j : Fin 3=>fun n z=>ENNReal.ofReal |(F n j z).val-(G j z).val|
  have hE (j : Fin 3) (n : ℕ) : Measurable (E j n) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp ((measurable_subtypeVal.comp (hF n j)).sub
      (measurable_subtypeVal.comp (hG j))))
  have hh (j : Fin 3) := clauseProductOnward_small (E j) (hE j) (hLim j)
  have hTot : Tendsto (fun n=>∑ j : Fin 3, ∫⁻ p,addressedOnward (fun _ : SignedClauseWorld=>3)
      (E j n ∘ actualClauseNamedStream) p ∂actualClauseNamedWorldLaw) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _=>hh j)
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hTot ε hε] with n hn
  refine le_trans ?_ hn
  rw [eLpNorm_one_eq_lintegral_eNorm ((trueClauseProduct_measurable (hF n)).sub
    (trueClauseProduct_measurable hG)).aestronglyMeasurable, ← lintegral_finsetSum]
  · apply lintegral_mono
    intro w
    let s := (univ : Finset (Fin 3)).filter (fun j=>j.val≠w.2)
    let a := fun j : Fin 3=>(F n j (actualClauseNamedStream (w.1,j.val))).val
    let b := fun j : Fin 3=>(G j (actualClauseNamedStream (w.1,j.val))).val
    have h := unit_product_sub_le_abs_sum s a b
      (fun j=>(F n j (actualClauseNamedStream (w.1,j.val))).property)
      (fun j=>(G j (actualClauseNamedStream (w.1,j.val))).property)
    simp only [Pi.sub_apply,Real.eNorm_eq_ofReal_abs]
    refine (ENNReal.ofReal_le_ofReal h).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>abs_nonneg _)]
    refine le_trans (b:=∑ j∈s,∑ k∈s,E j n (actualClauseNamedStream (w.1,k.val))) ?_ ?_
    · exact sum_le_sum (fun j hj => Finset.single_le_sum
        (f:=fun k : Fin 3 => E j n (actualClauseNamedStream (w.1,k.val))) (fun _ _=>zero_le) hj)
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>zero_le)
  · intro j _
    exact addressedOnward_measurable measurable_const ((hE j n).comp actualClauseNamedStream_measurable)

theorem actualClauseProduct_conditional_limit (F : ℕ→Fin 3→SignedLiteralStream→(Set.Icc (0:ℝ) 1))
    (G : Fin 3→SignedLiteralStream→(Set.Icc (0:ℝ) 1)) (hF : ∀ n j,Measurable (F n j)) (hG : ∀ j,Measurable (G j))
    (hLim : ∀ j,Tendsto (fun n=>∫⁻ w,ENNReal.ofReal
      |(F n j (actualVariableNamedStream w)).val-(G j (actualVariableNamedStream w)).val|
      ∂actualVariableNamedWorldLaw) atTop (𝓝 0)) :
    Tendsto (fun n=>eLpNorm
      (actualClauseNamedWorldLaw[trueClauseProduct (F n) |
          (inferInstance : MeasurableSpace (SignedLiteralEdgeReport n)).comap (atPortLabel ∘ actualClauseNamedRead n)] -
       actualClauseNamedWorldLaw[trueClauseProduct G |
          (inferInstance : MeasurableSpace ((n : ℕ)→SignedLiteralEdgeReport n)).comap
            (fun p n=>atPortLabel (actualClauseNamedRead n p))]) 1 actualClauseNamedWorldLaw)
      atTop (𝓝 0) := by
  let read := fun n=>atPortLabel ∘ actualClauseNamedRead n
  have hR (n : ℕ) : Measurable (read n) := (measurable_of_countable atPortLabel).comp (actualClauseNamedRead_measurable n)
  have hNest : ∀ i j,i≤j→∃ p : SignedLiteralEdgeReport j→SignedLiteralEdgeReport i,read i=p∘read j :=
    fun i j h=>⟨projectSignedReport h,actualClauseLabel_nested i j h⟩
  let A := countableReadFiltration read hR hNest
  have hI (P : Fin 3→SignedLiteralStream→(Set.Icc (0:ℝ) 1)) (hP : ∀ j,Measurable (P j)) :
      Integrable (trueClauseProduct P) actualClauseNamedWorldLaw :=
    (integrable_const (1:ℝ)).mono' (trueClauseProduct_measurable hP).aestronglyMeasurable
      (Eventually.of_forall fun p=>by
        have h : 0 ≤ trueClauseProduct P p ∧ trueClauseProduct P p ≤ 1 := trueClauseProduct_unit P p
        rw [Real.norm_eq_abs,abs_of_nonneg h.1]
        exact h.2)
  change Tendsto (fun n=>eLpNorm (actualClauseNamedWorldLaw[trueClauseProduct (F n)|A n] -
    actualClauseNamedWorldLaw[trueClauseProduct G |
      (inferInstance : MeasurableSpace ((n : ℕ)→SignedLiteralEdgeReport n)).comap (fun p n=>read n p)])
    1 actualClauseNamedWorldLaw) atTop (𝓝 0)
  rw [← countableReadFiltration_full read hR hNest]
  exact nested_condExp_perturbed_limit actualClauseNamedWorldLaw A
    (fun n=>trueClauseProduct (F n)) (trueClauseProduct G)
    (fun n=>hI _ (hF n)) (hI _ hG) (trueClauseProduct_L1 F G hF hG hLim)

#print axioms trueClauseProduct_L1
#print axioms actualClauseProduct_conditional_limit
end Response.SATModel.EnergyBridge

