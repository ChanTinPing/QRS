module

public import SATEnergyActualVariableProductLimit
@[expose] public section

/-! Heterogeneous variable continuations. Each *fixed* incoming position
has its own L1 limit. A finite initial segment and the vanishing tail
of the actual position suffice; no uniformity in the index and no
independence between the tests are required. -/
noncomputable section
open scoped Classical ENNReal BigOperators Topology
open MeasureTheory Finset Filter
namespace Response.SATModel.EnergyBridge

def trueVariableVector (F : ℕ→SignedLiteralStream→(Set.Icc (0:ℝ) 1)) (w : RootVariableWorld×ℕ) : ℝ :=
  ∏ j ∈ (univ : Finset (Fin (actualVariableDegree w.1))).filter (fun j=>j.val≠w.2),
    (F j.val (actualVariableNamedStream (w.1,j.val))).val

theorem trueVariableVector_measurable {F : ℕ→SignedLiteralStream→(Set.Icc (0:ℝ) 1)} (hF : ∀ j, Measurable (F j)) :
    Measurable (trueVariableVector F) := by
  let V : (RootVariableWorld×ℕ)×ℕ→ℝ := fun w =>
    ∏ j ∈ (univ : Finset (Fin w.2)),if j.val=w.1.2 then 1
      else (F j.val (actualVariableNamedStream (w.1.1,j.val))).val
  have hV : Measurable V := by
    apply measurable_from_prod_countable_left
    intro n
    change Measurable (fun w : RootVariableWorld×ℕ =>
      ∏ j : Fin n,if j.val=w.2 then 1 else (F j.val (actualVariableNamedStream (w.1,j.val))).val)
    apply Finset.measurable_prod
    intro j _
    refine Measurable.ite (measurable_const.eq measurable_snd).setOf measurable_const ?_
    exact measurable_subtypeVal.comp ((hF j.val).comp (actualVariableNamedStream_measurable.comp
      (measurable_fst.prodMk measurable_const)))
  have hW : Measurable (fun w : RootVariableWorld×ℕ => (w,actualVariableDegree w.1)) :=
    measurable_id.prodMk (actualVariableDegree_measurable.comp measurable_fst)
  have he : trueVariableVector F=V ∘ (fun w=> (w,actualVariableDegree w.1)) := by
    funext w
    simp only [trueVariableVector,V,Function.comp_apply]
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl (fun j _=>?_ )
    by_cases h : j.val=w.2 <;> simp [h]
  rw [he]
  exact hV.comp hW

theorem trueVariableVector_unit (F : ℕ→SignedLiteralStream→(Set.Icc (0:ℝ) 1)) (w : RootVariableWorld×ℕ) :
    trueVariableVector F w∈Set.Icc 0 1 :=
  ⟨prod_nonneg (fun i _=>(F i.val _).property.1),
   prod_le_one₀ (fun i _=>(F i.val _).property.1) (fun i _=>(F i.val _).property.2)⟩

/-- Select a test by its own physical position. The law is finite
and the error is bounded, so pointwise-in-position L1 limits suffice. -/
private theorem selectPosition_small {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure (Ω × ℕ)) [IsFiniteMeasure μ]
    (E : ℕ → ℕ → Ω × ℕ → ℝ≥0∞) (hE : ∀ n j, Measurable (E n j))
    (h1 : ∀ n j p, E n j p ≤ 1)
    (h0 : ∀ j, Tendsto (fun n => ∫⁻ p, E n j p ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ p, E n p.2 p ∂μ) atTop (𝓝 0) := by
  let S := fun K : ℕ => {p : Ω × ℕ | K ≤ p.2}
  have hm (K : ℕ) : MeasurableSet (S K) := by
    change MeasurableSet (Prod.snd ⁻¹' {k : ℕ | K ≤ k})
    exact measurable_snd (Set.to_countable {k : ℕ | K ≤ k}).measurableSet
  have ha : Antitone S := fun _ _ h _ hp => h.trans hp
  have hz : (⋂ K,S K) = ∅ := by
    ext p
    simp only [Set.mem_iInter,Set.mem_empty_iff_false]
    exact iff_false_intro (fun h => Nat.not_succ_le_self p.2 (h (p.2+1)))
  have ht := tendsto_measure_iInter_atTop (μ:=μ) (fun k => (hm k).nullMeasurableSet)
    ha ⟨0,measure_ne_top _ _⟩
  rw [hz,measure_empty] at ht
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  have eh : 0<ε/2 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨K,hK⟩ := (ENNReal.tendsto_nhds_zero.mp ht _ eh).exists
  have hs : Tendsto (fun n => ∑ j ∈ Finset.range K, ∫⁻ p,E n j p ∂μ) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.range K) (fun j _=>h0 j)
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hs _ eh] with n hn
  refine le_trans ?_ ((add_le_add hK hn).trans (by simp [ENNReal.add_halves]))
  have hu : (∫⁻ p,(S K).indicator (fun _ => (1 : ℝ≥0∞)) p ∂μ) = μ (S K) := by
    rw [lintegral_indicator (hm K)]
    simp
  rw [Function.comp_apply, ← hu, ← lintegral_finsetSum _ (fun j _ => hE n j),
    ← lintegral_add_left (measurable_const.indicator (hm K))]
  apply lintegral_mono
  intro p
  dsimp only
  by_cases h : K ≤ p.2
  · rw [Set.indicator_of_mem (show p ∈ S K from h)]
    exact (h1 n _ _).trans (le_add_right le_rfl)
  · exact le_add_left (Finset.single_le_sum (f:=fun j => E n j p)
      (fun _ _ => zero_le) (Finset.mem_range.mpr (lt_of_not_ge h)))

theorem trueVariableVector_L1 (F : ℕ→ℕ→SignedLiteralStream→(Set.Icc (0:ℝ) 1))
    (G : ℕ→SignedLiteralStream→(Set.Icc (0:ℝ) 1)) (hF : ∀ n j,Measurable (F n j)) (hG : ∀ j,Measurable (G j))
    (hLim : ∀ j,Tendsto (fun n=>∫⁻ p,ENNReal.ofReal |(F n j (actualClauseNamedStream p)).val-
      (G j (actualClauseNamedStream p)).val| ∂actualClauseNamedWorldLaw) atTop (𝓝 0)) :
    Tendsto (fun n=>eLpNorm (trueVariableVector (F n)-trueVariableVector G) 1 actualVariableNamedWorldLaw)
      atTop (𝓝 0) := by
  let E := fun n j (z : SignedLiteralStream) => ENNReal.ofReal |(F n j z).val-(G j z).val|
  have hE (n j : ℕ) : Measurable (E n j) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp ((measurable_subtypeVal.comp (hF n j)).sub
      (measurable_subtypeVal.comp (hG j))))
  have h1 (n j : ℕ) (z : SignedLiteralStream) : E n j z≤1 := by
    apply ENNReal.ofReal_le_one.mpr
    exact abs_le.mpr ⟨by linarith [(F n j z).property.1,(G j z).property.2],
      by linarith [(F n j z).property.2,(G j z).property.1]⟩
  let P := fun n j (p : RootVariableWorld×ℕ) => E n j (actualVariableNamedStream p)
  have hm (n j : ℕ) : Measurable (P n j) := (hE n j).comp actualVariableNamedStream_measurable
  have h0 (j : ℕ) : Tendsto (fun n => ∫⁻ p, P n j p ∂actualVariableNamedWorldLaw) atTop (𝓝 0) := by
    refine (hLim j).congr (fun n => ?_)
    change (∫⁻ p,E n j (actualClauseNamedStream p) ∂actualClauseNamedWorldLaw)=
      ∫⁻ p,E n j (actualVariableNamedStream p) ∂actualVariableNamedWorldLaw
    rw [← lintegral_map (hE n j) actualClauseNamedStream_measurable,
      ← lintegral_map (hE n j) actualVariableNamedStream_measurable,actualNamedWorld_shared_stream]
  have hs := selectPosition_small actualVariableNamedWorldLaw P hm
    (fun n j p=>h1 n j (actualVariableNamedStream p)) h0
  have hz (n : ℕ) : Measurable (fun p : RootVariableWorld×ℕ => P n p.2 p) := by
    apply measurable_from_prod_countable_left
    intro j
    exact (hm n j).comp (measurable_id.prodMk measurable_const)
  have hU := physicalOnward_vanishes rootedVariableMarkedLaw actualVariableDegree_measurable
    actualVariableDegree_sq_finite (fun n p => P n p.2 p) hz
    (fun n p => h1 n p.2 (actualVariableNamedStream p)) hs
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hU _ hε] with n hn
  refine le_trans ?_ hn
  rw [eLpNorm_real_one_as_lintegral _ _ ((trueVariableVector_measurable (hF n)).sub (trueVariableVector_measurable hG))]
  apply lintegral_mono
  intro w
  let s := (univ : Finset (Fin (actualVariableDegree w.1))).filter (fun j=>j.val≠w.2)
  let a := fun i : Fin (actualVariableDegree w.1)=>(F n i.val (actualVariableNamedStream (w.1,i.val))).val
  let b := fun i : Fin (actualVariableDegree w.1)=>(G i.val (actualVariableNamedStream (w.1,i.val))).val
  have h := unit_product_sub_le_abs_sum s a b
    (fun i=>(F n i.val (actualVariableNamedStream (w.1,i.val))).property)
    (fun i=>(G i.val (actualVariableNamedStream (w.1,i.val))).property)
  change ENNReal.ofReal |(∏ i∈s,a i)-(∏ i∈s,b i)|≤∑ i∈s,ENNReal.ofReal |a i-b i|
  exact (ENNReal.ofReal_le_ofReal h).trans_eq
    (ENNReal.ofReal_sum_of_nonneg (fun i _=>abs_nonneg _))

theorem actualVariableVector_conditional_limit (F : ℕ→ℕ→SignedLiteralStream→(Set.Icc (0:ℝ) 1))
    (G : ℕ→SignedLiteralStream→(Set.Icc (0:ℝ) 1)) (hF : ∀ n j,Measurable (F n j)) (hG : ∀ j,Measurable (G j))
    (hLim : ∀ j,Tendsto (fun n=>∫⁻ p,ENNReal.ofReal |(F n j (actualClauseNamedStream p)).val-
      (G j (actualClauseNamedStream p)).val| ∂actualClauseNamedWorldLaw) atTop (𝓝 0)) :
    Tendsto (fun n=>eLpNorm
      (actualVariableNamedWorldLaw[trueVariableVector (F n) |
          (inferInstance : MeasurableSpace (SignedLiteralEdgeReport n)).comap (atPortLabel ∘ actualVariableNamedRead n)] -
       actualVariableNamedWorldLaw[trueVariableVector G |
          (inferInstance : MeasurableSpace ((n : ℕ)→SignedLiteralEdgeReport n)).comap
            (fun p n=>atPortLabel (actualVariableNamedRead n p))]) 1 actualVariableNamedWorldLaw)
      atTop (𝓝 0) := by
  let read := fun n=>atPortLabel ∘ actualVariableNamedRead n
  have hR (n : ℕ) : Measurable (read n) := (measurable_of_countable atPortLabel).comp (actualVariableNamedRead_measurable n)
  have hNest : ∀ i j,i≤j→∃ p : SignedLiteralEdgeReport j→SignedLiteralEdgeReport i,read i=p∘read j :=
    fun i j h=>⟨projectSignedReport h,actualVariableLabel_nested i j h⟩
  let A := countableReadFiltration read hR hNest
  have hI (P : ℕ→SignedLiteralStream→(Set.Icc (0:ℝ) 1)) (hP : ∀ j, Measurable (P j)) :
      Integrable (trueVariableVector P) actualVariableNamedWorldLaw :=
    (integrable_const (1:ℝ)).mono' (trueVariableVector_measurable hP).aestronglyMeasurable
      (Eventually.of_forall fun p=>by
        have h : 0 ≤ trueVariableVector P p ∧ trueVariableVector P p ≤ 1 := trueVariableVector_unit P p
        rw [Real.norm_eq_abs,abs_of_nonneg h.1]
        exact h.2)
  change Tendsto (fun n=>eLpNorm (actualVariableNamedWorldLaw[trueVariableVector (F n)|A n] -
    actualVariableNamedWorldLaw[trueVariableVector G |
      (inferInstance : MeasurableSpace ((n : ℕ)→SignedLiteralEdgeReport n)).comap (fun p n=>read n p)])
    1 actualVariableNamedWorldLaw) atTop (𝓝 0)
  rw [← countableReadFiltration_full read hR hNest]
  exact nested_condExp_perturbed_limit actualVariableNamedWorldLaw A
    (fun n=>trueVariableVector (F n)) (trueVariableVector G)
    (fun n=>hI _ (hF n)) (hI _ hG) (trueVariableVector_L1 F G hF hG hLim)

#print axioms trueVariableVector_L1
#print axioms actualVariableVector_conditional_limit
end Response.SATModel.EnergyBridge

