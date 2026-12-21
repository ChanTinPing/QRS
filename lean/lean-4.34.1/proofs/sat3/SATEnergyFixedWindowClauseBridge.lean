module

public import SATEnergyFixedWindowClauseEntry
public import SATEnergyFixedWindowNativeGate
@[expose] public section

/- ClauseNaming -/

/-! The named-clause intensity is density times the sum of the three
genuine positions, not one arbitrary occurrence. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest


theorem named_three {f : SignedClauseWorld × ℕ → ℝ}
    (hf : Measurable f) (hi : Integrable f actualClauseNamedWorldLaw) :
    (∫ w,f w ∂actualClauseNamedWorldLaw) =
    Boundary.density * ∑ i : Fin 3,∫ w,f (w,i.val) ∂actualClauseSignedWordBase := by
  let μ := ENNReal.ofReal Boundary.density • actualClauseSignedWordBase
  let ν := fun i : ℕ => Measure.map (fun w => (w,i)) (μ.restrict {w | i<3})
  change (∫ w,f w ∂Measure.sum ν) = _
  change Integrable f (Measure.sum ν) at hi
  rw [integral_sum_measure hi,tsum_eq_sum (s:=Finset.range 3)]
  · rw [← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i h
    have he : {w : SignedClauseWorld | i.val<3} = univ := Set.eq_univ_of_forall fun _ => i.isLt
    unfold ν
    rw [he,Measure.restrict_univ,integral_map (show Measurable (fun w : SignedClauseWorld => (w,i.val))
      from measurable_id.prodMk measurable_const).aemeasurable
      hf.aestronglyMeasurable]
    unfold μ
    rw [integral_smul_measure,ENNReal.toReal_ofReal Boundary.density_pos.le,smul_eq_mul]
  · intro i h
    have he : {w : SignedClauseWorld | i<3} = ∅ := Set.eq_empty_of_forall_notMem fun _ h' =>
      h (Finset.mem_range.mpr h')
    simp [ν,he]

def testedEvent (s : Bool) (S : Set SignedLiteralStream) : Set SignedLiteralStream :=
  {y | (y.val 0).1=s ∧ y ∈ S}
theorem testedEvent_m (s : Bool) {S : Set SignedLiteralStream} (hS : MeasurableSet S) :
    MeasurableSet (testedEvent s S) :=
  ((measurableSet_singleton s).preimage
    (measurable_fst.comp ((measurable_pi_apply 0).comp measurable_subtypeVal))).inter hS

def entrance (i : Fin 3) (w : SignedClauseWorld) := actualClauseNamedStream (w,i.val)
theorem entrance_m (i : Fin 3) : Measurable (entrance i) :=
  actualClauseNamedStream_measurable.comp (measurable_id.prodMk measurable_const)

theorem entrance_stable (i : Fin 3) (S : Set SignedLiteralStream) :
    Stable (entrance i ⁻¹' S) := by
  intro p s r u hu
  have he : literalEdgeBits (literalClauseFront i (p,u)) =
      literalEdgeBits (literalClauseFront i (p,r)) := by
    have ha := congrArg Prod.fst hu
    have hb := congrArg (fun x => x.2.1) hu
    have hc := congrArg (fun x => x.2.2) hu
    change rootWarning u.1 = rootWarning r.1 at ha
    change rootWarning u.2.1 = rootWarning r.2.1 at hb
    change rootWarning u.2.2 = rootWarning r.2.2 at hc
    fin_cases i <;> simp [literalEdgeBits,literalClauseFront,literalFront,ha,hb,hc]
  have ht : entrance i ((p,u),s) = entrance i ((p,r),s) := by
    rw [entrance,entrance,view_clause,view_clause]
    apply Subtype.ext
    funext d
    change signedActualEdgeReport d (literalClauseFront i (p,u),s i) =
      signedActualEdgeReport d (literalClauseFront i (p,r),s i)
    simp only [signedActualEdgeReport,literalEdgeReport,he]
    rfl
  simp only [mem_preimage,ht]

#print axioms named_three
#print axioms entrance_stable
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end


/- ClauseWeight -/

/-! Reweight one actual slot as one half the marked edge law, still
keeping the two sibling signs and an arbitrary test on the entrance. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

abbrev SignPair := Bool × Bool
abbrev EdgePair := LiteralEdgeWorld × SignPair
theorem weight3 (i : Fin 3) (s : Bool) {S : Set SignedLiteralStream}
    (hS : MeasurableSet S) {F : EdgePair → ℝ}
    (hm : Measurable F) (hb : ∀ z, F z ∈ Icc (0:ℝ) 1) :
    (∫ w in entrance i ⁻¹' testedEvent s S,
      F (literalClauseFront i w.1,(siblings w.2 i).2) ∂actualClauseSignedWordBase) =
    (1/2) * ∫ w in view s ⁻¹' S, (∫ b,F (w,b) ∂signPairLaw) ∂rootedClauseWarningLaw := by
  let U := view s ⁻¹' S
  have hu : MeasurableSet U := hS.preimage (view_m s)
  let K : Set EdgeWithBits := {z | z.2.1=s ∧ z.1 ∈ U}
  have hk : MeasurableSet K :=
    ((measurableSet_singleton s).preimage (measurable_fst.comp measurable_snd)).inter
      (hu.preimage measurable_fst)
  let f : EdgeWithBits → ℝ := fun z => F (z.1,z.2.2)
  have hf : Measurable f := hm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  let H := K.indicator f
  have hi : Integrable H edgeBitsLaw := (bounded hf (fun _ => hb _)).indicator hk
  have he : entrance i ⁻¹' testedEvent s S = reorder i ⁻¹' K := by
    ext w
    rw [mem_preimage,entrance,view_clause]
    change (w.2 i = s ∧ view (w.2 i) (literalClauseFront i w.1) ∈ S) ↔
      w.2 i = s ∧ view s (literalClauseFront i w.1) ∈ S
    exact and_congr_right (fun h => by rw [h])
  rw [he,←integral_indicator (hk.preimage (reorder_preserved i).measurable)]
  change (∫ w,H (reorder i w) ∂actualClauseSignedWordBase) = _
  have hmH : Measurable H := hf.indicator hk
  rw [←integral_map (reorder_preserved i).measurable.aemeasurable
    hmH.aestronglyMeasurable,(reorder_preserved i).map_eq,
    integral_prod _ hi,←integral_indicator hu,←integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only
  by_cases hw : w ∈ U
  · rw [Set.indicator_of_mem hw]
    have hx : (fun z : signs3 => H (w,z)) =
        fun z => ({s} : Set Bool).indicator (fun _ => F (w,z.2)) z.1 := by
      funext z
      simp [H,K,Set.indicator,hw,f]
    rw [hx,integral_prod_symm]
    · simp only [integral_indicator (measurableSet_singleton s),setIntegral_const,measureReal_def,
        fair_scalar,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1 / 2),smul_eq_mul,integral_const_mul]
    · rw [←hx]
      exact (bounded ((hf.indicator hk).comp (measurable_const.prodMk measurable_id))
        (fun z => by
          change K.indicator f (w,z) ∈ _
          rw [Set.indicator]
          split
          · exact hb _
          simp))
  · rw [Set.indicator_of_notMem hw]
    simp [H,K,hw]

#print axioms weight3
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end


/- ClausePayment -/

/-! The (uniform) slot lottery and signs in a detached clause
have exactly the re-rooted physical weights. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

def siblingTest (t : Cyl) (s : Bool) (i : Fin 3) (w : EdgePair) : ℝ :=
  ∫ z, testPair t (plant s w.1 ((i,w.2),z)) ∂stack.prod stack
theorem sibling_m (t : Cyl) (s : Bool) (i : Fin 3) : Measurable (siblingTest t s i) := by
  have h : Measurable (fun z : EdgePair × Two => (z.1.1,((i,z.1.2),z.2))) := by fun_prop
  exact (((testPair_m t).comp (plant_m s)).comp h).stronglyMeasurable.integral_prod_right'.measurable
theorem sibling_b (t : Cyl) (s : Bool) (i : Fin 3) (w : EdgePair) :
    siblingTest t s i w ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun _ => (testPair_b _ _).1),?_⟩
  have hm : Measurable (fun z => testPair t (plant s w.1 ((i,w.2),z))) :=
    ((testPair_m t).comp (plant_m s)).comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id))
  have hu := integral_mono (bounded (ν:=stack.prod stack) hm (fun z => testPair_b _ _))
    (integrable_const (1:ℝ)) (fun z => (testPair_b _ _).2)
  simpa [siblingTest] using hu
def siblingMean (t : Cyl) (s : Bool) (i : Fin 3) (w : LiteralEdgeWorld) : ℝ :=
  ∫ z, siblingTest t s i (w,z) ∂signPairLaw

theorem askC_avg (t : Cyl) (s : Bool) (w : LiteralEdgeWorld) :
    askC t s w = (1/3) * ∑ i,siblingMean t s i w := by
  have hf : Integrable (fun z => testPair t (plant s w z)) pairSeed :=
    bounded (((testPair_m t).comp (plant_m s)).comp (measurable_const.prodMk measurable_id))
      (fun _ => testPair_b _ _)
  unfold askC pairSeed sibLaw
  unfold pairSeed sibLaw at hf
  have hh := hf.integral_prod_left
  rw [integral_prod _ hf,integral_prod _ hh, integral_fintype hh.integral_prod_left,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  have he : (Probe.uniform (Fin 3)).w i = 1/3 := by simp [Probe.uniform]
  rw [measureReal_def,probeMeasure_singleton_weight,he,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/3),smul_eq_mul]
  rfl

theorem sum_cost (t : Cyl) (s : Bool) {S : Set SignedLiteralStream} (hS : MeasurableSet S) :
    (∑ i : Fin 3,∫ w in entrance i ⁻¹' testedEvent s S,cost3 t i w ∂actualClauseSignedWordBase) =
       (3/2) * ∫ w in view s ⁻¹' S, askC t s w ∂rootedClauseWarningLaw := by
  have hx (i : Fin 3) : (∫ w in entrance i ⁻¹' testedEvent s S,cost3 t i w ∂actualClauseSignedWordBase) =
      (1/2) * ∫ w in view s ⁻¹' S, siblingMean t s i w ∂rootedClauseWarningLaw := by
    refine Eq.trans ?_ (weight3 i s hS (sibling_m t s i) (sibling_b t s i))
    exact setIntegral_congr_fun ((testedEvent_m s hS).preimage (entrance_m i)) fun w hw => by
        have he : w.2 i=s := by
          rw [mem_preimage,entrance,view_clause] at hw
          exact hw.1
        unfold cost3 resident
        rw [he]
        rfl
  have hi (i : Fin 3) : Integrable (siblingMean t s i) rootedClauseWarningLaw :=
    (bounded (ν:=rootedClauseWarningLaw.prod signPairLaw) (sibling_m t s i)
      (sibling_b t s i)).integral_prod_left
  simp_rw [hx,askC_avg]
  rw [← Finset.mul_sum,integral_const_mul,integral_finsetSum _ (fun i _ => (hi i).integrableOn)]
  ring
#print axioms sum_cost
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end


/- ClauseTransfer -/

/-! One-step clause comparison on the complete entrance sigma field.
The three physical slot tests are summed before conditioning, so the
proof does not require that a fixed entrance have the averaged law. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest


theorem sum_charge (g : UnitProbe) (hg : Measurable g) (s : Bool)
    {S : Set SignedLiteralStream} (hS : MeasurableSet S) :
    (∑ i : Fin 3,∫ w in entrance i ⁻¹' testedEvent s S,(g (entrance i w)).val
      ∂actualClauseSignedWordBase) =
       (3/2) * ∫ w in view s ⁻¹' S, (g (view s w)).val ∂rootedClauseWarningLaw := by
  let F := fun z : EdgePair => (g (view s z.1)).val
  have hm : Measurable F := measurable_subtypeVal.comp (hg.comp ((view_m s).comp measurable_fst))
  have hx (i : Fin 3) : (∫ w in entrance i ⁻¹' testedEvent s S,(g (entrance i w)).val
      ∂actualClauseSignedWordBase) =
      (1/2) * ∫ w in view s ⁻¹' S, (g (view s w)).val ∂rootedClauseWarningLaw := by
    refine Eq.trans ?_ ((weight3 i s hS hm (fun _ => (g _).property)).trans ?_)
    · exact setIntegral_congr_fun ((testedEvent_m s hS).preimage (entrance_m i)) fun w hw => by
        have he : w.2 i=s := by
          rw [mem_preimage,entrance,view_clause] at hw
          exact hw.1
        change (g (entrance i w)).val = _
        rw [entrance,view_clause,he]
    · simp [F]
  simp_rw [hx]
  rw [Fin.sum_univ_three]
  ring

theorem name_on {f : SignedClauseWorld × ℕ → ℝ}
    (hf : Measurable f) (hi : Integrable f actualClauseNamedWorldLaw)
    {U : Set SignedLiteralStream} (hu : MeasurableSet U) :
    (∫ w in actualClauseNamedStream ⁻¹' U,f w ∂actualClauseNamedWorldLaw) =
    Boundary.density * ∑ i : Fin 3,∫ w in entrance i ⁻¹' U,f (w,i.val) ∂actualClauseSignedWordBase := by
  have hh := hu.preimage actualClauseNamedStream_measurable
  rw [←integral_indicator hh,named_three (hf.indicator hh) (hi.indicator hh)]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [←integral_indicator (hu.preimage (entrance_m i))]
  rfl

theorem clause_transfer : ClauseTransfer := by
  intro k P T G g hG h p s S hS
  let U := testedEvent s S
  have hu : MeasurableSet U := testedEvent_m s hS
  have fm := cls_m P hG
  have fi := bounded (ν:=actualClauseNamedWorldLaw) fm (cls_b P G)
  have gm : Measurable (fun w => (g (actualClauseNamedStream w)).val) := measurable_subtypeVal.comp (p.1.comp actualClauseNamedStream_measurable)
  have gi := bounded (ν:=actualClauseNamedWorldLaw) gm (fun _ => (g _).property)
  have hp := projected_integral actualClauseNamedStream_measurable fi p hu
  rw [name_on fm fi hu,name_on gm gi hu] at hp
  have he := mul_left_cancel₀ Boundary.density_pos.ne' hp
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 3/2)
  rw [←sum_cost _ s hS,←sum_charge g p.1 s hS]
  refine le_trans ?_ he.le
  exact Finset.sum_le_sum fun i _ => native_gate P T G hG h i _ (entrance_stable i U)
    (hu.preimage (entrance_m i))

#print axioms clause_transfer
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end
