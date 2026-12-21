module

public import SATEnergyFixedWindowRootRevenue
@[expose] public section

/-! Pointwise upper comparison of a single incoming branch suffices. The
root test is not tilted. In particular no division by the probability
of incompatible warning triples is needed. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter
set_option Elab.async false
set_option maxHeartbeats 500000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

theorem avg_int {f : LiteralEdgeWorld → ℝ}
    (hf : Integrable f (clauseBareLaw ⊗ₘ clauseLegalMeasure)) (hn : ∀ w, 0 ≤ f w) :
    Integrable (fun p => ∫ r, f (p,r) ∂clauseLegalMeasure p) clauseBareLaw := by
  have h := ((Measure.integrable_compProd_iff hf.aestronglyMeasurable).mp hf).2
  simpa only [Real.norm_eq_abs,abs_of_nonneg (hn _)] using h

theorem compare_ground {f g : LiteralEdgeWorld → ℝ}
    (hf : Integrable f (clauseBareLaw ⊗ₘ clauseLegalMeasure)) (hn : ∀ w, 0 ≤ f w)
    (hg : Integrable g (clauseBareLaw ⊗ₘ clauseLegalMeasure)) (hm : ∀ w, 0 ≤ g w)
    (h : ∀ᵐ p ∂clauseBareLaw, ∀ᵐ r ∂clauseLegalMeasure p,
      finiteReadMean (clauseLegalMeasure p) clauseLocalWarnings (fun u => f (p,u))
        (clauseLocalWarnings r) ≤ g (p,r)) :
    (∫ w, f w ∂rootedClauseWarningLaw) ≤ ∫ w, g w ∂rootedClauseWarningLaw := by
  rw [rootedClauseWarningLaw,Measure.integral_compProd hf,Measure.integral_compProd hg]
  apply integral_mono_ae (avg_int hf hn) (avg_int hg hm)
  filter_upwards [((Measure.integrable_compProd_iff hf.aestronglyMeasurable).mp hf).1,
    ((Measure.integrable_compProd_iff hg.aestronglyMeasurable).mp hg).1,h] with p h₁ h₂ hp
  rw [← integral_condExp (f:=fun r => f (p,r)) bits_m.comap_le]
  apply integral_mono_ae integrable_condExp h₂
  filter_upwards [finiteReadMean_ae_condExp (clauseLegalMeasure p) bits_m _ h₁,hp] with r hr hu
  exact hr ▸ hu

theorem compare_given_sign {f g : SignedClauseWorld → ℝ}
    (hf : Integrable f actualClauseSignedWordBase) (hn : ∀ w, 0 ≤ f w)
    (hg : Integrable g actualClauseSignedWordBase) (hm : ∀ w, 0 ≤ g w)
    (h : ∀ᵐ p ∂clauseBareLaw, ∀ᵐ r ∂clauseLegalMeasure p, ∀ s : Signs,
      finiteReadMean (clauseLegalMeasure p) clauseLocalWarnings (fun u => f ((p,u),s))
        (clauseLocalWarnings r) ≤ g ((p,r),s)) :
    (∫ w, f w ∂actualClauseSignedWordBase) ≤ ∫ w, g w ∂actualClauseSignedWordBase := by
  unfold actualClauseSignedWordBase at *
  rw [integral_prod_symm _ hf,integral_prod_symm _ hg]
  apply integral_mono_ae hf.integral_prod_right hg.integral_prod_right
  filter_upwards [hf.prod_left_ae,hg.prod_left_ae] with s h₁ h₂
  exact compare_ground h₁ (fun _ => hn _) h₂ (fun _ => hm _)
    (h.mono fun _ hp => hp.mono fun _ hr => hr s)

def VRule (t : Cyl) (g : UnitProbe) : Prop :=
  ∀ᵐ p ∂clauseBareLaw, ∀ᵐ r ∂clauseLegalMeasure p, ∀ s : Signs, ∀ i : Fin 3,
    localValue t ((p,r),s) i ≤ (g (actualClauseNamedStream (((p,r),s),i.val))).val

theorem root_rule (h : ∀ t g, Law t false g → VRule t g) : RootRule := by
  intro p T G hG
  let _ := base_prob
  have hf : Measurable (score p T) := Measurable.ite
    ((nativeMarked_meas 0).eq measurable_const).setOf
    (Finset.measurable_prod _ fun i _ => (intVar_m _).comp (input_m i)) measurable_const
  have hb (w) : score p T w ∈ Set.Icc (0 : ℝ) 1 := by
    unfold score;split
    · exact ⟨Finset.prod_nonneg (fun _ _ => (intVar_b _ _).1),
        Finset.prod_le_one₀ (fun _ _ => (intVar_b _ _).1) (fun _ _ => (intVar_b _ _).2)⟩
    simp
  refine (score_integral p T).trans (compare_given_sign (bounded hf hb) (fun _ => (hb _).1)
    (payment_int _ (G:=G) (fun i => (hG i).measurable)) ?_ ?_)
  · intro w
    unfold payment
    split
    · exact Finset.prod_nonneg (fun i _ => (G i _).property.1)
    exact le_rfl
  have ht := ae_all_iff.mpr fun i => h (T i) (G i) (hG i)
  filter_upwards [factor p T,ht] with q hq ha
  filter_upwards [hq,ae_all_iff.mpr ha] with r hr hx
  intro s
  rw [hr s]
  simp only [payment,gate,decide_eq_true_eq]
  split
  · unfold trueClauseRootProduct
    rw [Fin.prod_univ_three,Fin.prod_univ_three]
    exact mul_le_mul
      (mul_le_mul (hx 0 s 0) (hx 1 s 1) (value_nn _ _ _) ((G 0 _).property.1))
      (hx 2 s 2) (value_nn _ _ _) (mul_nonneg ((G 0 _).property.1) ((G 1 _).property.1))
  exact le_rfl

theorem physical_from_variable (h : ∀ t g, Law t false g → VRule t g)
    (p : Redraw.PriceOffer newDraw) : Boundary.Realization 0 :=
  physical_realization (root_rule h) p
#print axioms physical_from_variable
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end
