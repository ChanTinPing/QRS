module

public import SATEnergyActualOppositeReindex
public import SATEnergyActualSoftReflectionLaw
@[expose] public section

/-!
# Reindex the complete true marked-clause event, including selection

Moving a physical occurrence within its opposite-sign list sends its
actual old clock record and labels to the new index. The old-root
vacancy and the particular outgoing stream are therefore jointly
unchanged before and after the one BP selection.
-/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory Filter Response.ER
namespace Response.SATModel.EnergyBridge

def oppReindexChildEquiv (p : WholeStar) (π : Equiv.Perm (Fin p.1.1)) :
    PhysicalChildIndex (gatherStar (reindexOppStar p π)) ≃ PhysicalChildIndex (gatherStar p) :=
  Equiv.sigmaCongrRight (fun s => (oppReindexFin p π s).prodCongr (Equiv.refl Bool))

theorem oppReindexReports_law (p : WholeStar) (π : Equiv.Perm (Fin p.1.1)) :
    MeasurePreserving (oppReindexReports p π) (rawChildHistories (gatherStar p))
      (rawChildHistories (gatherStar (reindexOppStar p π))) := by
  refine ⟨Measurable.of_eval (fun c => measurable_pi_apply (oppReindexChild p π c)),?_⟩
  let e := oppReindexChildEquiv p π
  let f := MeasurableEquiv.piCongrLeft (fun _ : PhysicalChildIndex (gatherStar (reindexOppStar p π)) => MarkedPath) e.symm
  have he : oppReindexReports p π = f := by
    funext r c
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => MarkedPath) e.symm r (e c)
    rw [Equiv.symm_apply_apply] at h
    exact h.symm
  let μ := fun c : PhysicalChildIndex (gatherStar (reindexOppStar p π)) =>
    halfFullKernel (indexedPhysicalHalf (gatherStar (reindexOppStar p π)) c)
  have he' (c : PhysicalChildIndex (gatherStar p)) :
      μ (e.symm c) = halfFullKernel (indexedPhysicalHalf (gatherStar p) c) := by
    unfold μ
    congr 1
    rw [oppReindexChild_bare]
    exact congrArg (indexedPhysicalHalf (gatherStar p)) (e.apply_symm_apply c)
  rw [he]
  unfold rawChildHistories
  simp_rw [← he']
  exact Measure.pi_map_piCongrLeft e.symm (β := fun _ => MarkedPath) μ

theorem oppReindexLabels_law (n : ℕ) (π : Equiv.Perm (Fin n)) (δ : UnitInterval) :
    MeasurePreserving (oppReindexLabels n π) (isolatedLabelLaw δ) (isolatedLabelLaw δ) := by
  let f := fun x : TapeAddress → ℕ → Option Bool × Bool => fun l => x (oppReindex_address n π l)
  let g := fun x : TapeAddress → Bool => fun l => x (oppReindex_address n π l)
  have hf : Measurable f := Measurable.of_eval (fun l => measurable_pi_apply (oppReindex_address n π l))
  have hg : Measurable g := Measurable.of_eval (fun l => measurable_pi_apply (oppReindex_address n π l))
  exact measurePreserving_pair
    ⟨hf,iid_read_injective _ _ (oppReindex_address_inj n π)⟩
    ⟨hg,iid_read_injective _ _ (oppReindex_address_inj n π)⟩

theorem oppReindex_kept (p : WholeStar) (π : Equiv.Perm (Fin p.1.1))
    (r : ChildHistoryFamily (gatherStar p)) (Z : HalfClockLabels) :
    oppReindexReports p π r ∈ keptChildHistories (gatherStar (reindexOppStar p π)) ↔
      r ∈ keptChildHistories (gatherStar p) := by
  let R := oppReindex_preserves_trace_input p π r Z
  change (_ ∨ _) ↔ (_ ∨ _)
  rw [R.armSafe true,R.armSafe false]

def rawMarkedRelaySet (p : WholeHalf) (i : Fin 3) (j t : ℕ) : Set (ChildHistoryFamily p × HalfClockLabels) :=
  (withStarLabels (Z:=HalfClockLabels) p ⁻¹' markedRelayEvent i j t) ∩
    (keptChildHistories p ×ˢ (Set.univ : Set HalfClockLabels))

theorem rawMarkedRelaySet_measurable (p : WholeHalf) (i : Fin 3) (j t : ℕ) :
    MeasurableSet (rawMarkedRelaySet p i j t) :=
  ((markedRelayEvent_measurable i j t).preimage (withStarLabels_measurable p)).inter
    ((keptChildHistories_measurable p).prod MeasurableSet.univ)

theorem oppReindex_marked_membership (p : WholeStar) (π : Equiv.Perm (Fin p.1.1))
    (r : ChildHistoryFamily (gatherStar p)) (Z : HalfClockLabels) (i : Fin 3)
    (j : Fin p.1.1) (t : ℕ) (hr : ∀ c d,(r c d).1 = indexedPhysicalHalf (gatherStar p) c) :
    (oppReindexReports p π r,oppReindexLabels p.1.1 π Z) ∈
      rawMarkedRelaySet (gatherStar (reindexOppStar p π)) i j.val t ↔
    (r,Z) ∈ rawMarkedRelaySet (gatherStar p) i (π j).val t := by
  let q := gatherStar (reindexOppStar p π)
  let P := gatherStar p
  let k := oppReindexReports p π r
  let W := oppReindexLabels p.1.1 π Z
  let R := oppReindex_preserves_trace_input p π r Z
  have hk (c : PhysicalChildIndex q) (d : ℕ) : (k c d).1 = indexedPhysicalHalf q c :=
    (hr (oppReindexChild p π c) d).trans (oppReindexChild_bare p π c).symm
  let a : Fin (actualArm q true).1 := j
  let b : Fin (actualArm P true).1 := π j
  have he (p : WholeHalf) (r : ChildHistoryFamily p) (Z : HalfClockLabels)
      (c : Fin (actualArm p true).1) :
      (r,Z) ∈ rawMarkedRelaySet p i c.val t ↔
      (trueSoft (starClockWorld i p r Z) none i ∧ isolatedClock i t (p,assembledHalf p r,Z) = t ∧
      actualClockHistory (starClockWorld i p r Z) (t+1) (some ((i,[]),true,c.val),0) t) ∧
      r ∈ keptChildHistories p := by
    have hb : (assembledHalf p r,Z) ∈ actualVacancyEvent i t ↔
      trueSoft (starClockWorld i p r Z) none i ∧ isolatedClock i t (p,assembledHalf p r,Z) = t := by
      change (isolatedHardRead i (assembledHalf p r)=none ∧ _) ↔
        (isolatedHard i (buildIsolatedHalf (assembledHalf p r,Z))=none ∧ _)
      rw [isolatedHard_matches]
      rfl
    change (((assembledHalf p r,Z) ∈ actualVacancyEvent i t ∧ _) ∧
      r ∈ keptChildHistories p ∧ Z ∈ (Set.univ : Set HalfClockLabels)) ↔ _
    rw [hb]
    simp only [Set.mem_univ,and_true,and_assoc]
    rfl
  change (k,W) ∈ rawMarkedRelaySet q i a.val t ↔ (r,Z) ∈ rawMarkedRelaySet P i b.val t
  rw [he,he,oppReindex_kept p π r Z]
  apply and_congr_left
  intro _
  have hS := R.soft i
  have hRest (hsoft : trueSoft (starClockWorld i q k W) none i) :
      (isolatedClock i t (q,assembledHalf q k,W) = t ∧
        actualClockHistory (starClockWorld i q k W) (t+1) (some ((i,[]),true,a.val),0) t) ↔
      (isolatedClock i t (P,assembledHalf P r,Z) = t ∧
        actualClockHistory (starClockWorld i P r Z) (t+1) (some ((i,[]),true,b.val),0) t) := by
    have hf := R.actualFirstClock i hsoft hk hr t
    have hL : actualClockHistory (starClockWorld i q k W) (t+1) (some ((i,[]),true,a.val),0) t ↔
        ∃ c : Bool,actualChildInput q k W (starChildAt q true a c) ∈ actualAskEvent i t false ∧
          actualChildInput q k W (starChildAt q true a (!c)) ∈ actualBootFalseEvent i t :=
      starRelay_exact q k W i true a t hsoft (fun _ d => hk _ d)
    have hR : actualClockHistory (starClockWorld i P r Z) (t+1) (some ((i,[]),true,b.val),0) t ↔
        ∃ c : Bool,actualChildInput P r Z (starChildAt P true b c) ∈ actualAskEvent i t false ∧
          actualChildInput P r Z (starChildAt P true b (!c)) ∈ actualBootFalseEvent i t :=
      starRelay_exact P r Z i true b t (hS.mp hsoft) (fun _ d => hr _ d)
    rw [hf,hL,hR]
    have hIndex : R.idx true a = b := rfl
    have hQ (c : Bool) : actualChildInput q k W (starChildAt q true a c) =
        actualChildInput P r Z (starChildAt P true b c) :=
      (R.same true a c).trans (congrArg (fun z => actualChildInput P r Z (starChildAt P true z c)) hIndex)
    simp_rw [hQ]
    rfl
  exact ⟨fun h => ⟨hS.mp h.1,(hRest h.1).mp h.2⟩,
         fun h => ⟨hS.mpr h.1,(hRest (hS.mpr h.1)).mpr h.2⟩⟩

theorem oppReindex_marked_raw_mass (p : WholeStar) (π : Equiv.Perm (Fin p.1.1))
    (δ : UnitInterval) (i : Fin 3) (j : Fin p.1.1) (t : ℕ)
    (hr : ∀ c,∀ᵐ r ∂halfFullKernel (indexedPhysicalHalf (gatherStar p) c),∀ d,
      (r d).1=indexedPhysicalHalf (gatherStar p) c) :
    ((rawChildHistories (gatherStar (reindexOppStar p π))).prod (isolatedLabelLaw δ))
      (rawMarkedRelaySet (gatherStar (reindexOppStar p π)) i j.val t) =
    ((rawChildHistories (gatherStar p)).prod (isolatedLabelLaw δ))
      (rawMarkedRelaySet (gatherStar p) i (π j).val t) := by
  have hm := measurePreserving_pair (oppReindexReports_law p π) (oppReindexLabels_law p.1.1 π δ)
  rw [← hm.map_eq,Measure.map_apply hm.measurable (rawMarkedRelaySet_measurable _ _ _ _)]
  apply measure_congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (trueRawChildren_all_windows _ hr)] with x hx
  exact oppReindex_marked_membership p π x.1 x.2 i j t hx

#print axioms oppReindex_marked_raw_mass
end Response.SATModel.EnergyBridge
