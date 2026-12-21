module

public import SATEnergyActualSoftTieBound
public import SATEnergyActualClockRepair
@[expose] public section

/-!
# An actual small clause-failure probability on the planted marked tree

A single common clock assignment is used for every variable, not
separate inconsistent assignments for the three endpoints. The
local failure assertion now follows from the true legal observations.
It is still a planted-tree assertion, not an ordinary formula result.
-/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory Filter Response.ER Finset
namespace Response.SATModel.EnergyBridge

def actualRootFailureSet (L : ℕ) : Set RootClockWorld :=
  {w | ∀ j : Fin 3,actualRootAssignment w L (namedRootPort none j).1 ≠ (namedRootPort none j).2}

theorem actualRootFailureSet_measurable (L : ℕ) : MeasurableSet (actualRootFailureSet L) := by
  apply Measurable.setOf
  apply Measurable.forall
  intro j
  exact ((actualRootAssignment_measurable L (namedRootPort none j).1).eq measurable_const).not

theorem softRoot_isolatedHard (w : RootClockWorld) (i : Fin 3) (hs : trueSoft w none i) :
    isolatedHard i (halfClockRestriction w i) = none := by
  let z := isolateClockHalf i (halfClockRestriction w i)
  have hm : tripleMarkAt z.1.2 i = tripleMarkAt w.1.2 i := by
    unfold z
    rw [isolateClockHalf_marked,ite_eq_left rfl]
    rfl
  have hn : ¬sceneIncoming z.1 (i,[]) := by
    simpa [sceneIncoming,receivedWarning] using isolateClockHalf_no_root_hit i (halfClockRestriction w i)
  have ht : ¬sceneIncoming w.1 (i,[]) := by
    simpa [sceneIncoming,receivedWarning] using softRoot_no_receivedWarning w i hs
  change sceneHardMark w.1 (i,[]) = none at hs
  change sceneHardMark z.1 (i,[]) = none
  simpa [sceneHardMark,hn,ht,hm] using hs

theorem softRoot_status_of_clock (w : RootClockWorld) (i : Fin 3) (L : ℕ) (hm : sceneMatches w.1)
    (hs : trueSoft w none i) :
    let k := firstClock L (trueCavityReq w (actualClockHistory w L) none i)
    let x := (tripleMarkAt w.1.2 i,clockLabelsAt w.2 i)
    isolatedStatus i L (buildIsolatedHalf x) =
      if h : k<L then Sum.inr (some ⟨k,h⟩) else Sum.inr none := by
  let X := halfClockRestriction w i
  have hx : buildIsolatedHalf (tripleMarkAt w.1.2 i,clockLabelsAt w.2 i) = X := by
    change (bareFromHistory (tripleMarkAt w.1.2 i),_) = (tripleBareAt w.1.1 i,_)
    rw [(hm.2 i).1]
    rfl
  have hH := softRoot_isolatedHard w i hs
  have hK := actualSoftRoot_clock_read w i L hs
  dsimp only
  rw [hx]
  unfold isolatedStatus
  rw [hH]
  change (if h : isolatedClock i L X < L then (Sum.inr (some ⟨isolatedClock i L X,h⟩) : ClockStatus (Fin L)) else Sum.inr none) = _
  rw [← hK]

theorem actualRootFailure_tie_cover (L : ℕ) (w : RootClockWorld) (hw : sceneMatches w.1) :
    w ∈ actualRootFailureSet L →
      w ∈ actualClausePairTie 0 1 L ∪
        (actualClausePairTie 0 2 L ∪ actualClausePairTie 1 2 L) := by
  intro hf
  obtain ⟨i,hi,j,hj,hij,he⟩ := actualRoot_failure_implies_tie w hw L hf
  have hS (k : Fin 3) (hk : k∈trueSoftSet w none) : trueSoft w none k := (Finset.mem_filter.mp hk).2
  have hI := softRoot_status_of_clock w i L hw (hS i hi)
  have hJ := softRoot_status_of_clock w j L hw (hS j hj)
  dsimp only at hI hJ
  rw [← he] at hJ
  let k := firstClock L (trueCavityReq w (actualClockHistory w L) none i)
  have ha : w ∈ actualClausePairTie i j L := by
    by_cases ht : k<L
    · change _ = (if h : k<L then _ else _) at hI hJ
      rw [dite_eq_left ht] at hI hJ
      exact Set.mem_iUnion.mpr ⟨some ⟨k,ht⟩,hI,hJ⟩
    · change _ = (if h : k<L then _ else _) at hI hJ
      rw [dite_eq_right ht] at hI hJ
      exact Set.mem_iUnion.mpr ⟨none,hI,hJ⟩
  fin_cases i <;> fin_cases j
  · exact ((by decide : ¬ ((0:Fin 3)<0)) hij).elim
  · exact Or.inl ha
  · exact Or.inr (Or.inl ha)
  · exact ((by decide : ¬ ((1:Fin 3)<0)) hij).elim
  · exact ((by decide : ¬ ((1:Fin 3)<1)) hij).elim
  · exact Or.inr (Or.inr ha)
  · exact ((by decide : ¬ ((2:Fin 3)<0)) hij).elim
  · exact ((by decide : ¬ ((2:Fin 3)<1)) hij).elim
  · exact ((by decide : ¬ ((2:Fin 3)<2)) hij).elim

theorem actualRootFailure_small (δ : UnitInterval) (L : ℕ) :
    (actualRootClockLaw δ (actualRootFailureSet L)).toReal ≤
      3*(δ.val/(1-(97/100:ℝ))+(1-δ.val)^L) := by
  let μ := actualRootClockLaw δ
  let A := actualClausePairTie 0 1 L
  let B := actualClausePairTie 0 2 L
  let C := actualClausePairTie 1 2 L
  have hM : ∀ᵐ w ∂μ,sceneMatches w.1 :=
    Measure.quasiMeasurePreserving_fst.ae actualRootedClause_matches
  have h := measure_mono_ae (μ:=μ) (by
    filter_upwards [hM] with w hw
    exact actualRootFailure_tie_cover L w hw)
  have hle := h.trans ((measure_union_le A (B∪C)).trans (add_le_add le_rfl (measure_union_le B C)))
  have hA : μ A ≠ ∞ := measure_ne_top _ _
  have hB : μ B ≠ ∞ := measure_ne_top _ _
  have hC : μ C ≠ ∞ := measure_ne_top _ _
  have hR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hA,ENNReal.add_ne_top.mpr ⟨hB,hC⟩⟩) hle
  rw [ENNReal.toReal_add hA (ENNReal.add_ne_top.mpr ⟨hB,hC⟩),ENNReal.toReal_add hB hC] at hR
  exact hR.trans ((add_le_add (actualClausePairTie_bound δ 0 1 (by decide) L)
    (add_le_add (actualClausePairTie_bound δ 0 2 (by decide) L)
      (actualClausePairTie_bound δ 1 2 (by decide) L))).trans_eq (by ring))

theorem actualRootFailure_arbitrarily_small {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : UnitInterval,0 < δ.val ∧ ∃ L : ℕ,
      (actualRootClockLaw δ (actualRootFailureSet L)).toReal < ε := by
  let δ : UnitInterval := ⟨min (1/2) (ε/400),⟨le_min (by norm_num) (by positivity),
    (min_le_left _ _).trans (by norm_num)⟩⟩
  have h0 : 0 < δ.val := lt_min (by norm_num) (by positivity)
  obtain ⟨L,hL⟩ := exists_pow_lt_of_lt_one (by positivity : 0<ε/6) (show 1-δ.val<1 by linarith)
  have hδ : δ.val ≤ ε/400 := min_le_right _ _
  have h := actualRootFailure_small δ L
  refine ⟨δ,h0,L,?_⟩
  norm_num at h
  linarith

#print axioms actualRootFailure_arbitrarily_small
#print axioms actualRootFailure_tie_cover
#print axioms actualRootFailure_small
end Response.SATModel.EnergyBridge
