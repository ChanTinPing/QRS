module

public import SATEnergyActualPairTie
public import SATEnergyActualAdoptionAtom
@[expose] public section

/-!
# Execute the actual legal-clause tie estimate under the original root law

Integrating the clause conditioning is inside the unchanged bare
experiment. For distinct endpoints their two bare halves are
independent, even though their selected hard marks and clocks need
not be independent.
-/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Response.ER Finset
namespace Response.SATModel.EnergyBridge

section IntegrateLabels
variable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) [IsProbabilityMeasure μ] (K : Kernel A B) [IsMarkovKernel K]
    (ν : Measure C) [IsProbabilityMeasure ν]

theorem compProdWithLabels_measureReal {S : Set (B × C)} (hm : MeasurableSet S) :
    (((μ ⊗ₘ K).prod ν) ((fun x : (A × B) × C => (x.1.2,x.2)) ⁻¹' S)).toReal =
      ∫ a,((K a).prod ν S).toReal ∂μ := by
  let H := fun a c => K a ((fun b : B => (b,c)) ⁻¹' S)
  have hH : Measurable (Function.uncurry H) := by
    have hS : MeasurableSet ((fun x : (A × C) × B => (x.2,x.1.2)) ⁻¹' S) :=
      ((_root_.measurable_snd).prodMk (measurable_snd.comp measurable_fst)) hm
    exact Kernel.measurable_kernel_prodMk_left (κ := K.comap Prod.fst measurable_fst) hS
  have h₁ : ((μ ⊗ₘ K).prod ν) ((fun x : (A × B) × C => (x.1.2,x.2)) ⁻¹' S) =
      ∫⁻ c,∫⁻ a,H a c ∂μ ∂ν := by
    have hs : MeasurableSet ((fun x : (A × B) × C => (x.1.2,x.2)) ⁻¹' S) :=
      hm.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    rw [Measure.prod_apply_symm hs]
    apply lintegral_congr
    intro c
    have hc : MeasurableSet ((fun x : A × B => (x.2,c)) ⁻¹' S) :=
      hm.preimage ((measurable_snd : Measurable (Prod.snd : A × B → B)).prodMk measurable_const)
    change (μ ⊗ₘ K) ((fun x : A × B => (x.2,c)) ⁻¹' S) = _
    rw [Measure.compProd_apply hc]
    rfl
  have h₂ : (∫⁻ c,∫⁻ a,H a c ∂μ ∂ν) = ∫⁻ a,(K a).prod ν S ∂μ := by
    rw [← lintegral_lintegral_swap hH.aemeasurable]
    exact lintegral_congr (fun a => (Measure.prod_apply_symm hm).symm)
  rw [h₁,h₂]
  have hK : Measurable (fun a => (K a).prod ν S) := by
    have hg := (K.prod (Kernel.const A ν)).measurable_coe hm
    simpa only [Kernel.prod_apply,Kernel.const_apply] using hg
  exact (integral_toReal hK.aemeasurable (Eventually.of_forall (fun a => measure_lt_top _ _))).symm
end IntegrateLabels

def actualClausePairAtom (i j : Fin 3) (L : ℕ) (t : Option (Fin L)) : Set RootClockWorld :=
  (fun w : RootClockWorld => (w.1.2,w.2)) ⁻¹' rawClausePairAtom i j L t

theorem actualClausePairAtom_measurable (i j : Fin 3) (L : ℕ) (t : Option (Fin L)) :
    MeasurableSet (actualClausePairAtom i j L t) :=
  (rawClausePairAtom_measurable _ _ _ _).preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

theorem actualClausePairAtom_integral (δ : UnitInterval) (i j : Fin 3) (L : ℕ) (t : Option (Fin L)) :
    (actualRootClockLaw δ (actualClausePairAtom i j L t)).toReal =
      ∫ p,(((clauseLegalMeasure p).prod (actualClockLabelLaw δ)) (rawClausePairAtom i j L t)).toReal ∂clauseBareLaw :=
  compProdWithLabels_measureReal clauseBareLaw clauseLegalMeasure (actualClockLabelLaw δ)
    (rawClausePairAtom_measurable _ _ _ _)

theorem actualPairBare_independent (i j : Fin 3) (h : i≠j) :
    MeasurePreserving (fun p : BareTriple => (tripleBareAt p i,tripleBareAt p j))
      clauseBareLaw (wholeBareLaw.prod wholeBareLaw) := by
  have h01 : MeasurePreserving (fun p : BareTriple => (p.1,p.2.1))
      clauseBareLaw (wholeBareLaw.prod wholeBareLaw) :=
    measurePreserving_pair (MeasurePreserving.id _)
      ⟨measurable_fst,Measure.fst_prod⟩
  have h02 : MeasurePreserving (fun p : BareTriple => (p.1,p.2.2))
      clauseBareLaw (wholeBareLaw.prod wholeBareLaw) :=
    measurePreserving_pair (MeasurePreserving.id _)
      ⟨measurable_snd,Measure.snd_prod⟩
  have h12 : MeasurePreserving (fun p : BareTriple => p.2)
      clauseBareLaw (wholeBareLaw.prod wholeBareLaw) := ⟨measurable_snd,Measure.snd_prod⟩
  have hs : MeasurePreserving (@Prod.swap WholeHalf WholeHalf) (wholeBareLaw.prod wholeBareLaw)
      (wholeBareLaw.prod wholeBareLaw) := Measure.measurePreserving_swap
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · exact h01
  · exact h02
  · exact hs.comp h01
  · exact (h rfl).elim
  · exact h12
  · exact hs.comp h02
  · exact hs.comp h12
  · exact (h rfl).elim

#print axioms actualClausePairAtom_integral
#print axioms actualPairBare_independent
end Response.SATModel.EnergyBridge
