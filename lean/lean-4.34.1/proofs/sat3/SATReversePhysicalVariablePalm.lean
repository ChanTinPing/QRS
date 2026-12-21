module

public import SATEnergyFullPositiveWordPalm
@[expose] public section

/-! Disintegrate the physical socket law over its actual edge and
then draw only a uniform insertion position. The position is uniform
*conditional on the arm length*, never an independent fresh degree. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter ProbabilityTheory
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def palmDegree (w : LiteralEdgeWorld) := (recoverBareStar w.1.1).2.1

theorem palmDegree_measurable : Measurable palmDegree :=
  countedDegreeNat_measurable.comp (measurable_snd.comp
    (recoverBareStar_measurable.comp (measurable_fst.comp measurable_fst)))

def addressAverage (F : ℕ→LiteralEdgeWorld→ℝ≥0∞) (w : LiteralEdgeWorld) : ℝ≥0∞ :=
  (((palmDegree w+1:ℕ):ℝ≥0∞)⁻¹ * ∑ i : Fin (palmDegree w+1), F i.val w)

def addressAverageAt {A : Type*} (F : ℕ→A→ℝ≥0∞) (n : ℕ) (z : A) : ℝ≥0∞ :=
  (((n+1:ℕ):ℝ≥0∞)⁻¹ * ∑ i : Fin (n+1), F i.val z)

theorem addressAverageAt_measurable {A : Type*} [MeasurableSpace A]
    (F : ℕ→A→ℝ≥0∞) (n : ℕ) (h : ∀ i,Measurable (F i)) :
    Measurable (addressAverageAt F n) := by
  have hs := Finset.measurable_sum (Finset.univ : Finset (Fin (n+1)))
    (f:=fun i : Fin (n+1)=> F i.val) (fun i _=>h i.val)
  have hr : Measurable (fun _ : A=>(((n+1:ℕ):ℝ≥0∞)⁻¹)) := measurable_const
  exact hr.mul hs

theorem selectAt_generic {A : Type*} [MeasurableSpace A] (a : A→ℕ)
    (R : ℕ→A→ℝ≥0∞) (ha : Measurable a) (h : ∀ n,Measurable (R n)) :
    Measurable (fun w => R (a w) w) := by
  have hH : Measurable (fun z : A×ℕ=>R z.2 z.1) := by
    apply measurable_from_prod_countable_left
    intro n
    exact h n
  exact hH.comp (measurable_id.prodMk ha)

theorem addressAverage_generic {A : Type*} [MeasurableSpace A] (a : A→ℕ)
    (F : ℕ→A→ℝ≥0∞) (ha : Measurable a) (h : ∀ i,Measurable (F i)) :
    Measurable (fun w => addressAverageAt F (a w) w) := by
  exact selectAt_generic a (addressAverageAt F) ha (fun n => addressAverageAt_measurable F n h)

theorem addressAverage_measurable {F : ℕ→LiteralEdgeWorld→ℝ≥0∞} (h : ∀ i,Measurable (F i)) :
    Measurable (addressAverage F) := addressAverage_generic _ _ palmDegree_measurable h

theorem edge_unfold_layers {H : LiteralEdgeWorld→ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ w,H w ∂rootedClauseWarningLaw)=
    ∑' n : ℕ,ENNReal.ofReal (Response.ER.poissonMass Response.SATModel.Boundary.rate n) *
      (∫⁻ z, ∫⁻ r,H (restoredBareOfLayer n z,r) ∂clauseLegalMeasure (restoredBareOfLayer n z)
        ∂(wholeChildPrior.toMeasure.prod (piReport wholeChildPrior.toMeasure n)).prod wholeStarArm.toMeasure) := by
  let J := fun b : BareTriple=>∫⁻ r,H (b,r) ∂clauseLegalMeasure b
  have hJ : Measurable J := hH.lintegral_kernel_prod_right' (κ:=clauseLegalMeasure)
  let K := J∘appendedOppositeEdgeBare
  have hK : Measurable K := hJ.comp appendedOppositeEdgeBare_preserving.measurable
  rw [rootedClauseWarningLaw,Measure.lintegral_compProd hH]
  change (∫⁻ b,J b ∂clauseBareLaw)=_
  rw [← appendedOppositeEdgeBare_preserving.lintegral_comp hJ]
  change (∫⁻ b,K b ∂wholeStarLaw.prod wholeChildPrior.toMeasure)=_
  rw [lintegral_prod K hK.aemeasurable,actualStar_integral_positive_layers hK.lintegral_prod_right',
    max_eq_left Response.SATModel.Boundary.rate_pos.le]
  apply tsum_congr
  intro n
  congr 1
  let μ := wholeChildPrior.toMeasure
  let η := piReport μ n
  let τ := wholeStarArm.toMeasure
  let M : OldArmLayer n × WholeClauseHalf→ℝ≥0∞ := K ∘ Prod.map (starFromLayer n) id
  have hM : Measurable M := hK.comp ((starFromLayer_measurable n).prodMap measurable_id)
  have hSwap := (Measure.measurePreserving_swap (μ:=μ) (ν:=η.prod τ)).comp
    (measurePreserving_prodAssoc μ η τ)
  change (∫⁻ u : OldArmLayer n,∫⁻ e,M (u,e) ∂μ ∂η.prod τ)=_
  rw [← lintegral_prod M hM.aemeasurable]
  exact (hSwap.lintegral_comp hM).symm

theorem edge_uniform_address_unfold {F : ℕ→LiteralEdgeWorld→ℝ≥0∞} (h : ∀ i,Measurable (F i)) :
    (∫⁻ w,addressAverage F w ∂rootedClauseWarningLaw)=
      (∑' n : ℕ,ENNReal.ofReal (Response.ER.poissonMass Response.SATModel.Boundary.rate n) *
        (((n+1:ℕ):ℝ≥0∞)⁻¹ *
          (∫⁻ z,∑ i : Fin (n+1), ∫⁻ r,F i.val (restoredBareOfLayer n z,r)
              ∂clauseLegalMeasure (restoredBareOfLayer n z)
            ∂(wholeChildPrior.toMeasure.prod (piReport wholeChildPrior.toMeasure n)).prod wholeStarArm.toMeasure))) := by
  rw [edge_unfold_layers (addressAverage_measurable h)]
  apply tsum_congr
  intro n
  congr 1
  rw [← lintegral_const_mul' _ _ (by simp)]
  apply lintegral_congr
  intro z
  let b := restoredBareOfLayer n z
  have he (r : MarkedTriple) : palmDegree (b,r)=n := by
    unfold palmDegree b restoredBareOfLayer appendedOppositeEdgeBare
    dsimp only
    rw [recoverBareStar_gather]
    rfl
  change (∫⁻ r,addressAverage F (b,r) ∂clauseLegalMeasure b)=_
  have ht : (fun r=>addressAverage F (b,r)) = fun r=>
      (((n+1:ℕ):ℝ≥0∞)⁻¹ * ∑ i : Fin (n+1), F i.val (b,r)) := by
    funext r
    exact congrArg (fun m=>(((m+1:ℕ):ℝ≥0∞)⁻¹ * ∑ i : Fin (m+1), F i.val (b,r))) (he r)
  rw [ht]
  rw [lintegral_const_mul' _ _ (by simp)]
  congr 1
  exact lintegral_finsetSum (Finset.univ : Finset (Fin (n+1)))
    (f:=fun i r=>F i.val (b,r)) (fun i _=>(h i.val).comp measurable_prodMk_left)

#print axioms edge_uniform_address_unfold
end Response.SATModel.ReverseReport
