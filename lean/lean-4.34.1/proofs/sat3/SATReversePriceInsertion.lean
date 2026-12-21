module

public import SATReverseVariableDebt
public import SATReversePairMean
public import SATEnergyActualMovedMark
public import SATEnergyActualSlotLayerAE
@[expose] public section

noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Response.SATModel.CensusReturn Filter Set
namespace Response.SATModel.ReverseReport

variable {d m n : ℕ} {Γ : SignedReports d}


open Response.ER Response.SATSign.Schur NorthRoundState

def addedGap (K : HalfReader d) (q : WholeHalf × WholeClauseHalf) :=
  insertedWeight bareRound q.1 (pairY q.2) * realClauseGap K q.2

theorem addedGap_range (K : HalfReader d) (q : WholeHalf × WholeClauseHalf) :
    addedGap K q ∈ Icc 0 1 := by
  have h := insertedWeight_range bareRound q.1 (pairY_mem q.2)
  have he : realClauseGap K q.2 ∈ Icc 0 1 := gap_range _
  exact ⟨mul_nonneg h.1 he.1,(mul_le_of_le_one_right h.1 he.2).trans h.2⟩

theorem addedGap_meas (K : HalfReader d) : Measurable (addedGap K) :=
  ((insertedWeight_measurable bareRound).comp
    (measurable_fst.prodMk (pairY_meas.comp measurable_snd))).mul ((measure_gapC K).comp measurable_snd)

theorem price_of_removing (k : ℕ) (a : Fin (k+1) → WholeClauseHalf)
    (b : CountedReport WholeClauseHalf) (j : Fin (k+1))
    (hv : bareValid (reconstructBareOpp (k+1) (a,b)))
    (ho : bareValid (reconstructBareOpp k (Fin.removeNth j a,b)))
    (hc : bareValid (a j).1 ∧ bareValid (a j).2) :
    bareRound.witness (reconstructBareOpp (k+1) (a,b)) *
      bareRound.C (reconstructBareOpp (k+1) (a,b)) =
    insertedWeight bareRound (reconstructBareOpp k (Fin.removeNth j a,b)) (pairY (a j)) := by
  let p : WholeStar := (⟨k+1,a⟩,b)
  let q : WholeStar := (⟨k,Fin.removeNth j a⟩,b)
  have hA : bareRound.A (gatherStar p) = bareRound.A (gatherStar q)*(1-pairY (a j)) := by
    rw [(bareRound_actual (gatherStar p) hv).1,(bareRound_actual (gatherStar q) ho).1,pairY,
      (bareRound_actual _ hc.1).2.2,(bareRound_actual _ hc.2).2.2]
    rw [← appendOpposite_trueA q (a j),← movedSlot_is_appended k a b j]
    exact (oppReindex_trueA p (moveLastIndex j)).symm
  have hD : bareRound.D (gatherStar p) = bareRound.D (gatherStar q) := by
    rw [(bareRound_actual (gatherStar p) hv).2.1,(bareRound_actual (gatherStar q) ho).2.1]
    rfl
  change northWitnessEval (fieldU (bareRound.A (gatherStar p)) (bareRound.D (gatherStar p))) *
    fieldC (bareRound.A (gatherStar p)) (bareRound.D (gatherStar p)) =
      insertedWeight bareRound (gatherStar q) (pairY (a j))
  rw [hA,hD]
  rfl

theorem price_layer (K : HalfReader d) (k : ℕ) :
    ∀ᵐ x ∂(piReport wholeChildPrior.toMeasure k).prod wholeStarArm.toMeasure,
      weightedDebt K (reconstructBareOpp k x) ≤ (0:ℝ) +
        conditionalListMark (fun j z=>addedGap K (reconstructBareOpp j (z.2,x.2),z.1)) k x.1 := by
  cases k with
  | zero =>
    exact .of_forall fun ⟨a,b⟩=>by
      rw [weightedDebt,actualDebt,reconstructBareOpp,recoverBareStar_gather]
      simp [armDebt,conditionalListMark]
  | succ k =>
    have ha : ∀ᵐ x ∂(piReport wholeChildPrior.toMeasure (k+1)).prod wholeStarArm.toMeasure,
        ∀ j : Fin (k+1), bareValid (reconstructBareOpp k (Fin.removeNth j x.1,x.2)) ∧
          bareValid (x.1 j).1 ∧ bareValid (x.1 j).2 :=
      ae_all_iff.mpr (fun j=>(fixedPhysicalOffLayer_ae bareValid_ae j).and
        (fixedPhysicalChosenChild_ae bareValid_ae j))
    filter_upwards [fixedPhysicalLayer_ae' bareValid_ae (k+1),ha] with x hv h
    rcases x with ⟨a,b⟩
    let p := reconstructBareOpp (k+1) (a,b)
    have hw : 0 ≤ bareRound.witness p :=
      zero_le_one.trans (northWitnessEval_range (bareRound.U_range p)).1
    have hd : actualDebt K p ≤ ∑ j,realClauseGap K (a j) := by
      rw [actualDebt,show p=gatherStar (⟨k+1,a⟩,b) from rfl,recoverBareStar_gather]
      exact min_le_right _ _
    rw [weightedDebt,←mul_assoc,zero_add]
    refine (mul_le_mul_of_nonneg_left hd (mul_nonneg hw (bareRound.C_range p).1)).trans_eq ?_
    rw [Finset.mul_sum,conditionalListMark]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (· * realClauseGap K (a j)) (price_of_removing k a b j hv (h j).1 (h j).2)

theorem paidV_le (K : HalfReader d) :
    paidV variableTest K ≤ ENNReal.ofReal (clausePayment bareRound wholeBareLaw (realClauseGap K)) := by
  have he := actual_poisson_state_cover_ae wholeChildPrior.toMeasure wholeStarArm.toMeasure
    reconstructBareOpp reconstructBareOpp_measurable
    (weightedDebt K) (fun _ => (0:ℝ)) (addedGap K)
    (debt_measurable K) measurable_const (addedGap_meas K)
    (debt_unit K) (fun _ => (show (0:ℝ) ∈ Set.Icc 0 0 from ⟨le_rfl,le_rfl⟩))
    (addedGap_range K) Boundary.rate_pos.le (price_layer K)
  dsimp only at he
  rw [wholeBare_reconstructed_Poisson,integral_zero,zero_add] at he
  rw [paidV_eq]
  exact ENNReal.ofReal_le_ofReal he

#print axioms price_of_removing
#print axioms paidV_le
end Response.SATModel.ReverseReport
