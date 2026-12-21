module

public import SATReverseActualJointRefresh
@[expose] public section

/-! Lift the two updates to the original finite bare-window law.
The compared distribution loses exactly the two named child shapes,
and retains the prefix and the other frontier positions. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory ProbabilityTheory
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def dualMaskedShapeCell (k d : ℕ) (s : BareShape d) (lab : ShapeLeaves d s→BareShape k)
    (i j : ShapeLeaves d s) : Set (FieldWindow (k+d)) :=
  (readBareShape (k+d)) ⁻¹' {w | ∃ u : ShapeLeaves d s→BareShape k,
    w=cutBareShape k d s u ∧ ∀ l,l≠i → l≠j → u l=lab l}

theorem dualMaskedShapeCell_measurable (k d : ℕ) (s : BareShape d)
    (lab : ShapeLeaves d s→BareShape k) (i j : ShapeLeaves d s) :
    MeasurableSet (dualMaskedShapeCell k d s lab i j) :=
  (Set.to_countable _).measurableSet.preimage (readBareShape_measurable _)

theorem cutWindow_dual_mask (k d : ℕ) (s : BareShape d)
    (lab : ShapeLeaves d s→BareShape k) (i j : ShapeLeaves d s) :
    (cutWindow k d s) ⁻¹' dualMaskedShapeCell k d s lab i j = dualOutside k d lab i j := by
  ext z
  simp only [Set.mem_preimage,dualMaskedShapeCell,cutWindow_fullShape,Set.mem_ofPred_eq,
    (cutBareShape_injective k d s).eq_iff,dualOutside,Set.mem_univ_pi,reportFibre]
  constructor
  · rintro ⟨u,hu,h⟩ l
    by_cases hl : l=i ∨ l=j
    · simp [hl]
    · rw [ite_eq_right hl,Set.mem_preimage,Set.mem_singleton_iff]
      exact (congrFun hu l).trans (h l (not_or.mp hl).1 (not_or.mp hl).2)
  · intro H
    refine ⟨_,rfl,fun l hi hj=>?_⟩
    simpa only [ite_eq_right (not_or.mpr ⟨hi,hj⟩),Set.mem_preimage,Set.mem_singleton_iff] using H l

theorem dual_mask_independent_of_hidden (k d : ℕ) (s : BareShape d)
    (lab lab' : ShapeLeaves d s→BareShape k) (i j : ShapeLeaves d s)
    (h : ∀ l,l≠i → l≠j → lab l=lab' l) :
    dualMaskedShapeCell k d s lab i j=dualMaskedShapeCell k d s lab' i j := by
  ext z
  constructor
  · rintro ⟨u,hu,ha⟩
    exact ⟨u,hu,fun l hi hj => (ha l hi hj).trans (h l hi hj)⟩
  · rintro ⟨u,hu,ha⟩
    exact ⟨u,hu,fun l hi hj => (ha l hi hj).trans (h l hi hj).symm⟩

theorem actual_cut_dual_masked_given (k d : ℕ) (s : BareShape d)
    (lab : ShapeLeaves d s→BareShape k) (i j : ShapeLeaves d s) (hs : actualCutMass k d s≠0) :
    ProbabilityTheory.cond (bareWindowLaw (k+d)).toMeasure (dualMaskedShapeCell k d s lab i j) =
      (ProbabilityTheory.cond (cutFrontier k d s) (dualOutside k d lab i j)).map
      (cutWindow k d s) := by
  have hsub : dualMaskedShapeCell k d s lab i j ⊆ reportFibre (readWindowPrefix k d) s := by
    rintro z ⟨u,hu,_⟩
    change readWindowPrefix k d z=s
    rw [readWindowPrefix_eq_shaped,hu,readBarePrefix_of_graft]
  have hm := dualMaskedShapeCell_measurable k d s lab i j
  conv_lhs =>
    rw [← Set.inter_eq_right.mpr hsub,
      ← cond_cond_eq_cond_inter (reportFibre_measurable (readWindowPrefix_measurable k d) s) hm]
  rw [actual_cut_given_prefix k d s hs,
    cond_map_preimage_exact _ (cutWindow_measurable k d s) hm,cutWindow_dual_mask]

def jointOracle {I X B : Type} (i j : I) (g : (I→X)→B) (p : ((I→X)×X)×X) : B×B :=
  (g p.1.1,g (replaceBoth i j p))

theorem jointOracle_measurable {I X B : Type} [MeasurableSpace X] [MeasurableSpace B]
    (i j : I) {g : (I→X)→B} (hg : Measurable g) : Measurable (jointOracle i j g) := by
  have hU (l : I) : Measurable (fun p : (I→X)×X => Function.update p.1 l p.2) := measurable_update'
  exact (hg.comp (measurable_fst.comp measurable_fst)).prodMk
    (hg.comp ((hU j).comp (((hU i).comp measurable_fst).prodMk measurable_snd)))

theorem actual_joint_refresh_marginals {B : Type} [MeasurableSpace B]
    (k d : ℕ) (s : BareShape d) (lab : ShapeLeaves d s→BareShape k)
    (i j : ShapeLeaves d s) (hij : i≠j)
    (hOld : (bareWindowLaw (k+d)).toMeasure
       (reportFibre (readBareShape (k+d)) (cutBareShape k d s lab)) ≠ 0)
    (g : FieldWindow (k+d)→B) (hg : Measurable g) :
    let C := (physicalJointSource k d s lab i).map (jointOracle i j (g ∘ cutWindow k d s))
    C.map Prod.fst =
      (ProbabilityTheory.cond (bareWindowLaw (k+d)).toMeasure
        (reportFibre (readBareShape (k+d)) (cutBareShape k d s lab))).map g ∧
    C.map Prod.snd =
      (ProbabilityTheory.cond (bareWindowLaw (k+d)).toMeasure
        (dualMaskedShapeCell k d s lab i j)).map g := by
  have hs : actualCutMass k d s ≠ 0 := by
    intro he
    exact hOld (nonpos_iff_eq_zero.mp ((measure_mono ((fullShape_sub_masked k d s lab i).trans
      (physicalMaskedShapeCell_sub_prefix k d s lab i))).trans_eq he))
  have hLive : (cutFrontier k d s)
      (frontierOutside k d lab i ∩ ((fun z : ShapeLeaves d s→FieldWindow k => z i) ⁻¹'
        reportFibre (readBareShape k) (lab i))) ≠ 0 := by
    rw [frontierOutside_with_last,cutWindow_oldShape_cell]
    rw [old_shape_mass_uses_cut k d s lab i] at hOld
    exact (mul_ne_zero_iff.mp hOld).2
  have hf := hg.comp (cutWindow_measurable k d s)
  have hpair := jointOracle_measurable i j hf
  constructor
  · have he := (exact_physical_window_refresh k d s lab i hs hLive g hg).1
    rw [Measure.map_map measurable_fst (refreshOraclePair_measurable i hf)] at he
    rw [Measure.map_map measurable_fst hpair,← he]
    change ((physicalWindowRefreshSource k d s lab i).prod (bareWindowLaw k).toMeasure).map
      (((g ∘ cutWindow k d s) ∘ Prod.fst) ∘ Prod.fst) = _
    rw [← Measure.map_map (hf.comp measurable_fst) measurable_fst,Measure.map_fst_prod,
      measure_univ,one_smul]
    rfl
  · have h := joint_frontier_preserving k d s lab i j hij hLive
    rw [Measure.map_map measurable_snd hpair,actual_cut_dual_masked_given k d s lab i j hs,
      Measure.map_map hg (cutWindow_measurable k d s)]
    change (physicalJointSource k d s lab i).map ((g ∘ cutWindow k d s) ∘ replaceBoth i j) = _
    rw [← Measure.map_map hf h.measurable,h.map_eq]

#print axioms dual_mask_independent_of_hidden
#print axioms actual_joint_refresh_marginals
end Response.SATModel.ReverseReport
