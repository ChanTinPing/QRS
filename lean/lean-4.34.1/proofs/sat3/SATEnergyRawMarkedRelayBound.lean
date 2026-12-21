module

public import SATEnergyTrueMarkedInputProduct
public import SATEnergyActualInsertionNormalizer
@[expose] public section

/-!
# The true three-part last-occurrence charge on one appended clause

Before the parent's one BP normalization, the physical marked request
is covered by independent off-path vacancy, one child's current false
request, and the other child's available false state. The off-path
vacancy retains its original selection mass. The conclusion is in
nonnegative measure form to separate the underlying experiment from
the later real-valued Schur budget.
-/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Response.ER
namespace Response.SATModel.EnergyBridge

def markedRelayEvent (i : Fin 3) (n t : ℕ) : Set MarkAndLabels :=
  actualVacancyEvent i t ∩ {x | let w := inputClockWorld i x
    actualClockHistory w (t+1) (some ((i,[]),true,n),0) t}

theorem markedRelayEvent_measurable (i : Fin 3) (n t : ℕ) : MeasurableSet (markedRelayEvent i n t) :=
  (actualVacancyEvent_measurable i t).inter
    ((((actualClockHistory_measurable (t+1)) (some ((i,[]),true,n),0) t).comp
      (inputClockWorld_measurable i)).setOf)

def rawOffVacancy (q : WholeHalf) (i : Fin 3) (t : ℕ) : Set (ChildHistoryFamily q × HalfClockLabels) :=
  withStarLabels (Z:=HalfClockLabels) q ⁻¹' actualVacancyEvent i t

theorem rawOffVacancy_measurable (q : WholeHalf) (i : Fin 3) (t : ℕ) :
    MeasurableSet (rawOffVacancy q i t) :=
  (actualVacancyEvent_measurable i t).preimage (withStarLabels_measurable q)

theorem rawOffVacancy_kept (q : WholeHalf) (i : Fin 3) (t : ℕ) :
    rawOffVacancy q i t ⊆ keptChildHistories q ×ˢ (Set.univ : Set HalfClockLabels) := by
  rintro ⟨r,Z⟩ hx
  have hh : (assembledHalf q r,Z) ∈ actualVacancyEvent i t := hx
  have hS : trueSoft (starClockWorld i q r Z) none i := by
    change isolatedHard i (buildIsolatedHalf (assembledHalf q r,Z)) = none
    exact (isolatedHard_matches i _).trans hh.1
  have h := (starClockWorld_soft i q r Z).mp hS
  exact ⟨Or.inl h.1,Set.mem_univ _⟩

theorem rawOffVacancy_mass (δ : UnitInterval) (i : Fin 3) (t : ℕ) :
    ∀ᵐ q ∂wholeBareLaw, ((rawChildHistories q).prod (isolatedLabelLaw δ)) (rawOffVacancy q i t) =
      (physicalRoundInput δ) q (actualVacancyEvent i t)*ENNReal.ofReal (windowNormalizer q) := by
  filter_upwards [actualFullHalf_event_same_labels (isolatedLabelLaw δ),goodBare_ae] with q hq hg
  have he := hq (actualVacancyEvent i t) (actualVacancyEvent_measurable i t)
  rw [physicalRoundInput,Kernel.prod_apply,Kernel.const_apply]
  change ((halfFullKernel q).prod (isolatedLabelLaw δ)) (actualVacancyEvent i t) =
    ((rawChildHistories q).prod (isolatedLabelLaw δ)) ((rawOffVacancy q i t) ∩ _) /
      ENNReal.ofReal (windowNormalizer q) at he
  rw [Set.inter_eq_left.mpr (rawOffVacancy_kept q i t)] at he
  have hw : ENNReal.ofReal (windowNormalizer q) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (visibleOneNormalizer_pos q hg))
  rw [he,ENNReal.div_mul_cancel hw ENNReal.ofReal_ne_top]

def patchedMarkedInput (p : WholeStar) (e : WholeClauseHalf)
    (x : ChildHistoryFamily (gatherStar (appendOpposite p e)) × ThreeHalfLabels) :=
  (x.1,patchHalfLabels p.1.1 x.2)

theorem patchHalfLabels_measurable (k : ℕ) : Measurable (patchHalfLabels k) := by
  let g := fun x : Fin 3 → TapeAddress → ℕ → Option Bool × Bool =>
    fun a : TapeAddress => x (patchLabelIndex k a).1 (patchLabelIndex k a).2
  let h := fun x : Fin 3 → TapeAddress → Bool =>
    fun a : TapeAddress => x (patchLabelIndex k a).1 (patchLabelIndex k a).2
  have h1 : Measurable g := Measurable.of_eval (fun a =>
    (measurable_pi_apply (patchLabelIndex k a).2).comp (measurable_pi_apply (patchLabelIndex k a).1))
  have h2 : Measurable h := Measurable.of_eval (fun a =>
    (measurable_pi_apply (patchLabelIndex k a).2).comp (measurable_pi_apply (patchLabelIndex k a).1))
  change Measurable (Prod.map g h)
  exact h1.prodMap h2

theorem patchedMarkedInput_measurable (p : WholeStar) (e : WholeClauseHalf) :
    Measurable (patchedMarkedInput p e) :=
  measurable_fst.prodMk ((patchHalfLabels_measurable p.1.1).comp measurable_snd)

theorem patchedMarkedInput_law (p : WholeStar) (e : WholeClauseHalf) (δ : UnitInterval) :
    MeasurePreserving (patchedMarkedInput p e) (rawMarkedRelayInput p e δ)
      ((rawChildHistories (gatherStar (appendOpposite p e))).prod (isolatedLabelLaw δ)) := by
  refine ⟨patchedMarkedInput_measurable p e,?_⟩
  unfold rawMarkedRelayInput
  change Measure.map (Prod.map id (patchHalfLabels p.1.1)) _ = _
  rw [← Measure.map_prod_map _ _ measurable_id (patchHalfLabels_measurable p.1.1),Measure.map_id,
    physicalPatchLabels_exact]

theorem patchOffPathVacancy (p : WholeStar) (rr : ChildHistoryFamily (gatherStar p))
    (i : Fin 3) (t : ℕ) (Z : ThreeHalfLabels) :
    (rr,patchHalfLabels p.1.1 Z) ∈ rawOffVacancy (gatherStar p) i t ↔
      (rr,readHalfLabelGroup Z 0) ∈ rawOffVacancy (gatherStar p) i t := by
  change (isolatedHardRead i (assembledHalf (gatherStar p) rr) = none ∧
    isolatedClock i t (buildIsolatedHalf (assembledHalf (gatherStar p) rr,patchHalfLabels p.1.1 Z)) = t) ↔
    (isolatedHardRead i (assembledHalf (gatherStar p) rr) = none ∧
    isolatedClock i t (buildIsolatedHalf (assembledHalf (gatherStar p) rr,readHalfLabelGroup Z 0)) = t)
  exact and_congr_right (fun _ => by
    change (isolatedClock i t (gatherStar p,assembledHalf _ rr,patchHalfLabels p.1.1 Z) = t) ↔
      (isolatedClock i t (gatherStar p,assembledHalf _ rr,readHalfLabelGroup Z 0) = t)
    rw [patchOffPathLabels])

theorem rawMarkedRelayInput_cover (p : WholeStar) (e : WholeClauseHalf) (δ : UnitInterval) (i : Fin 3) (t : ℕ)
    (hChild : ∀ b : Bool,∀ᵐ r ∂halfFullKernel (if b then e.2 else e.1),∀ d,
      (r d).1 = if b then e.2 else e.1) :
    let P := gatherStar (appendOpposite p e)
    let q := gatherStar p
    ((rawChildHistories P).prod (isolatedLabelLaw δ))
      (withStarLabels (Z:=HalfClockLabels) P ⁻¹' markedRelayEvent i p.1.1 t) ≤
      ((rawChildHistories q).prod (isolatedLabelLaw δ)) (rawOffVacancy q i t) *
      (((physicalRoundInput δ) e.1) (actualAskEvent i t false) *
          ((physicalRoundInput δ) e.2) (actualBootFalseEvent i t) +
        ((physicalRoundInput δ) e.1) (actualBootFalseEvent i t) *
          ((physicalRoundInput δ) e.2) (actualAskEvent i t false)) := by
  dsimp only
  let P := gatherStar (appendOpposite p e)
  let q := gatherStar p
  let R := rawMarkedRelayInput p e δ
  let f := patchedMarkedInput p e
  let g := splitMarkedRelayInput p e
  let E := withStarLabels (Z:=HalfClockLabels) P ⁻¹' markedRelayEvent i p.1.1 t
  let S := rawOffVacancy q i t
  let G := actualAskEvent i t false
  let B := actualBootFalseEvent i t
  let L := (physicalRoundInput δ) e.1
  let H := (physicalRoundInput δ) e.2
  have hE : MeasurableSet E := (markedRelayEvent_measurable _ _ _).preimage (withStarLabels_measurable P)
  have hG : MeasurableSet G := actualAskEvent_measurable _ _ _
  have hB : MeasurableSet B := actualBootFalseEvent_measurable _ _
  have hS : MeasurableSet S := rawOffVacancy_measurable _ _ _
  have hprod := rawMarkedRelayInput_split p e δ
  have hOff (b : Bool) :
      ∀ᵐ x ∂R,∀ d,(x.1 (appendedChildAt p e b) d).1 = indexedPhysicalHalf P (appendedChildAt p e b) := by
    have hμ : ∀ᵐ r ∂halfFullKernel (indexedPhysicalHalf P (appendedChildAt p e b)),
      ∀ d,(r d).1 = indexedPhysicalHalf P (appendedChildAt p e b) := by
      rw [appendedChild_bare p e b]
      exact hChild b
    exact Measure.quasiMeasurePreserving_fst.ae (
      (measurePreserving_eval (μ := fun c : PhysicalChildIndex P =>
        halfFullKernel (indexedPhysicalHalf P c)) (appendedChildAt p e b)).quasiMeasurePreserving.ae hμ)
  have hAll : ∀ᵐ x ∂R,∀ b d,(x.1 (appendedChildAt p e b) d).1 =
      indexedPhysicalHalf P (appendedChildAt p e b) := by rw [ae_all_iff]; exact hOff
  have hsub : ∀ᵐ x ∂R,x ∈ f ⁻¹' E → x ∈ g ⁻¹' ((S ×ˢ (G ×ˢ B)) ∪ (S ×ˢ (B ×ˢ G))) := by
    filter_upwards [hAll] with x hx
    intro h
    let z := patchHalfLabels p.1.1 x.2
    change (assembledHalf P x.1,z) ∈ markedRelayEvent i p.1.1 t at h
    have hp := actualMarkedRelay_three_input_cover p e x.1 z i t hx ⟨
      (isolatedHard_matches i (assembledHalf P x.1,z)).trans h.1.1,h.1.2,h.2⟩
    have hV : (restrictKeptReports p e x.1,readHalfLabelGroup x.2 0) ∈ S :=
      (patchOffPathVacancy p _ i t x.2).mp hp.1
    obtain ⟨b,hb,hc⟩ := hp.2
    cases b
    · have hB := patchMarkedChildLabels p.1.1 false x.2
      have hC := patchMarkedChildLabels p.1.1 true x.2
      change (x.1 (appendedChildAt p e false),labelBelow z (true,p.1.1,false)) ∈ G at hb
      change (x.1 (appendedChildAt p e true),labelBelow z (true,p.1.1,true)) ∈ B at hc
      rw [hB] at hb
      rw [hC] at hc
      exact Or.inl ⟨hV,hb,hc⟩
    · have hB := patchMarkedChildLabels p.1.1 true x.2
      have hC := patchMarkedChildLabels p.1.1 false x.2
      change (x.1 (appendedChildAt p e true),labelBelow z (true,p.1.1,true)) ∈ G at hb
      change (x.1 (appendedChildAt p e false),labelBelow z (true,p.1.1,false)) ∈ B at hc
      rw [hB] at hb
      rw [hC] at hc
      exact Or.inr ⟨hV,hc,hb⟩
  change ((rawChildHistories P).prod (isolatedLabelLaw δ)) E ≤
    ((rawChildHistories q).prod (isolatedLabelLaw δ)) S*(L G*H B+L B*H G)
  rw [← (patchedMarkedInput_law p e δ).map_eq,Measure.map_apply (patchedMarkedInput_measurable p e) hE]
  calc
    _ ≤ R (g ⁻¹' ((S ×ˢ (G ×ˢ B)) ∪ (S ×ˢ (B ×ˢ G)))) := measure_mono_ae hsub
    _ = (((rawChildHistories q).prod (isolatedLabelLaw δ)).prod (L.prod H))
          ((S ×ˢ (G ×ˢ B)) ∪ (S ×ˢ (B ×ˢ G))) := by
        rw [← hprod.map_eq,Measure.map_apply hprod.measurable ((hS.prod (hG.prod hB)).union (hS.prod (hB.prod hG)))]
    _ ≤ _ := by
      refine (measure_union_le _ _).trans_eq ?_
      rw [Measure.prod_prod,Measure.prod_prod,Measure.prod_prod,Measure.prod_prod,mul_add]

#print axioms rawOffVacancy_mass
#print axioms rawMarkedRelayInput_cover
end Response.SATModel.EnergyBridge
