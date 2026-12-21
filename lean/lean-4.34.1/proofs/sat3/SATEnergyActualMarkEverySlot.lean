module

public import SATEnergyActualSlotLayerAE
public import SATEnergyActualRelayWeight
public import SATEnergyActualMovedMark
public import SATEnergyActualNorthCalibration
@[expose] public section

/-!
# The actual response charge holds at every marked slot on every finite arity

The same finite layer supplies the physically valid full, deleted,
reordered-full, and two child bare environments. The appended-clause
calculation therefore charges the literal original position without
discarding history or invoking a pointwise conditional version on null
environments.
-/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory Filter Response.ER
namespace Response.SATModel.EnergyBridge

def selectedRelayKernelExact (δ : UnitInterval) (p : WholeHalf) : Prop :=
  ∀ S : Set MarkAndLabels,MeasurableSet S →
    (halfFullKernel p).prod (isolatedLabelLaw δ) S =
      ((rawChildHistories p).prod (isolatedLabelLaw δ))
        ((withStarLabels (Z:=HalfClockLabels) p ⁻¹' S) ∩
          (keptChildHistories p ×ˢ (Set.univ : Set HalfClockLabels))) /
        ENNReal.ofReal (windowNormalizer p)

theorem selectedRelayKernel_ae (δ : UnitInterval) :
    ∀ᵐ p ∂wholeBareLaw,selectedRelayKernelExact δ p :=
  actualFullHalf_event_same_labels (isolatedLabelLaw δ)

theorem reindex_relay_probability
    (p : WholeStar) (π : Equiv.Perm (Fin p.1.1)) (δ : UnitInterval) (i : Fin 3) (j : Fin p.1.1) (t : ℕ)
    (hp : selectedRelayKernelExact δ (gatherStar p))
    (hq : selectedRelayKernelExact δ (gatherStar (reindexOppStar p π)))
    (hr : ∀ c,∀ᵐ r ∂halfFullKernel (indexedPhysicalHalf (gatherStar p) c),∀ d,
      (r d).1=indexedPhysicalHalf (gatherStar p) c) :
    (physicalRoundInput δ) (gatherStar (reindexOppStar p π)) (markedRelayEvent i j.val t) =
      (physicalRoundInput δ) (gatherStar p) (markedRelayEvent i (π j).val t) := by
  rw [physicalRoundInput,Kernel.prod_apply,Kernel.prod_apply,Kernel.const_apply,Kernel.const_apply,
    hq _ (markedRelayEvent_measurable _ _ _),hp _ (markedRelayEvent_measurable _ _ _)]
  rw [oppReindex_normalizer]
  congr 1
  exact oppReindex_marked_raw_mass p π δ i j t hr

theorem actualMarkedLayer_weight (δ : UnitInterval) (i : Fin 3) (t n : ℕ) :
    let T := actualNorthRound δ i t
    let G := actualNorthAsk δ i t false
    ∀ᵐ x ∂(piReport wholeChildPrior.toMeasure (n+1)).prod wholeStarArm.toMeasure,∀ j : Fin (n+1),
      T.witness (reconstructBareOpp (n+1) x) *
        ((physicalRoundInput δ) (reconstructBareOpp (n+1) x) (markedRelayEvent i j.val t)).toReal ≤
      T.twoMarks G (reconstructBareOpp n (Fin.removeNth j x.1,x.2),x.1 j) := by
  let T := actualNorthRound δ i t
  let G := actualNorthAsk δ i t false
  dsimp only
  rw [ae_all_iff]
  intro j
  have hValid := validRoundEnv_ae δ i
  have hExact := selectedRelayKernel_ae δ
  have hR := actualChildren_preserve_ae physicalHalf_all_windows_measurable physicalHalf_all_windows_ae
  have hBoot := rawRootBootFalse_exact δ i t
  filter_upwards [
    fixedPhysicalLayer_ae' hValid (n+1),fixedPhysicalLayer_ae' hExact (n+1),
    fixedPhysicalLayer_ae' hR (n+1),
    fixedPhysicalOffLayer_ae hValid j,fixedPhysicalOffLayer_ae (rawOffVacancy_mass δ i t) j,
    fixedPhysicalReorderedLayer_ae hValid (moveLastIndex j),
    fixedPhysicalReorderedLayer_ae hExact (moveLastIndex j),
    fixedPhysicalChosenChild_ae hValid j,fixedPhysicalChosenChild_ae hBoot j,
    fixedPhysicalChosenChild_ae physicalHalf_all_windows_ae j] with x hvfull hefull hr hvoff hmoff
      hvmove hemove hvchild hbchild hmchild
  rcases x with ⟨a,b⟩
  let P : WholeStar := (⟨n+1,a⟩,b)
  let Q : WholeStar := (⟨n,Fin.removeNth j a⟩,b)
  let e := a j
  let π := moveLastIndex j
  let p := gatherStar P
  let q := gatherStar Q
  let f := gatherStar (appendOpposite Q e)
  have hmove : reindexOppStar P π = appendOpposite Q e := movedSlot_is_appended n a b j
  have hef : selectedRelayKernelExact δ f := by
    change selectedRelayKernelExact δ (gatherStar (reindexOppStar P π)) at hemove
    rwa [hmove] at hemove
  have hvf : validRoundEnv δ i f := by
    change validRoundEnv δ i (gatherStar (reindexOppStar P π)) at hvmove
    rwa [hmove] at hvmove
  have hfprob : (physicalRoundInput δ) f (markedRelayEvent i n t) =
      (physicalRoundInput δ) p (markedRelayEvent i j.val t) := by
    have hs := reindex_relay_probability P π δ i (Fin.last n) t hefull (by rw [hmove]; exact hef) hr
    have he : (π (Fin.last n)).val = j.val := congrArg Fin.val (moveLastFun_at_last j)
    rw [hmove,he] at hs
    exact hs
  have hfU : T.U f = T.U p := by
    have hif := actualNorthRound_valid δ i t f hvf
    have hip := actualNorthRound_valid δ i t p hvfull
    change fieldU (T.A f) (T.D f) = fieldU (T.A p) (T.D p)
    rw [hif.1,hif.2.1,hip.1,hip.2.1]
    change fieldU (trueRoundA (gatherStar (appendOpposite Q e))) (trueRoundD (gatherStar (appendOpposite Q e))) =
      fieldU (trueRoundA (gatherStar P)) (trueRoundD (gatherStar P))
    rw [← hmove]
    unfold trueRoundA trueRoundD
    rw [oppReindex_trueA,oppReindex_trueD]
  have hBoth (d : Bool) : ∀ᵐ r ∂halfFullKernel (if d then e.2 else e.1),∀ n,
      (r n).1 = if d then e.2 else e.1 := by cases d; exact hmchild.1; exact hmchild.2
  have hreal := actualAppendedRelay_real Q e δ i t hBoth hef hmoff hvoff.1 hvf.1 hbchild.1 hbchild.2
  have hw := actualAppendedRelay_weight Q e δ i t hvoff hvf hvchild.1 hvchild.2 hreal
  dsimp only at hw
  change T.witness f * ((physicalRoundInput δ) f (markedRelayEvent i n t)).toReal ≤
    T.twoMarks G (q,e) at hw
  have hW : T.witness f = T.witness p := congrArg northWitnessEval hfU
  rw [hW,hfprob] at hw
  exact hw

#print axioms actualMarkedLayer_weight
end Response.SATModel.EnergyBridge
