module

public import SATEnergyFixedWindowPhys
@[expose] public section

/-! Read the selected variable back from the complete edge.
The only extra randomness is its original rank in the occurrence arm. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

open ReverseReport

def reinInput (n : ℕ) (w : LiteralEdgeWorld) : JointLayerInput n :=
  (((w.1.2,fun j => rawClauseAt j.val (recoverDeletedInput w.1).1.1),
    (recoverDeletedInput w.1).1.2),w.2)

theorem reinInput_m (n : ℕ) : Measurable (reinInput n) := by
  have h := measurable_fst.comp (recoverDeletedInput_measurable.comp measurable_fst :
    Measurable (fun w : LiteralEdgeWorld => recoverDeletedInput w.1))
  exact (((measurable_snd.comp measurable_fst).prodMk
    (Measurable.of_eval fun j : Fin n => (rawClauseAt_measurable j.val).comp
      (measurable_fst.comp h))).prodMk (measurable_snd.comp h)).prodMk measurable_snd

def reinAt (i n : ℕ) (w : LiteralEdgeWorld) : RootVariableWorld :=
  restoredLayerVarWorld n ⟨min i n, Nat.lt_succ_of_le (min_le_right _ _)⟩ (reinInput n w)
def rein (i : ℕ) (w : LiteralEdgeWorld) : RootVariableWorld := reinAt i (palmDegree w) w

theorem rein_m (i : ℕ) : Measurable (rein i) := by
  have h : Measurable (fun z : LiteralEdgeWorld × ℕ => reinAt i z.2 z.1) := by
    apply measurable_from_prod_countable_left
    intro n
    let a : Fin (n+1) := ⟨min i n, Nat.lt_succ_of_le (min_le_right _ _)⟩
    change Measurable (restoredLayerVarWorld n a ∘ reinInput n)
    exact (restoredLayerVarWorld_measurable n a).comp (reinInput_m n)
  exact h.comp (measurable_id.prodMk palmDegree_measurable)

theorem rein_restored (n : ℕ) (i : Fin (n+1)) (z : JointLayerInput n) :
    rein i.val (restoredBareOfLayer n z.1,z.2) = restoredLayerVarWorld n i z := by
  let w : LiteralEdgeWorld := (restoredBareOfLayer n z.1,z.2)
  have hn : palmDegree w = n := by
    unfold palmDegree w restoredBareOfLayer appendedOppositeEdgeBare
    dsimp only
    rw [recoverBareStar_gather]
    rfl
  have he : reinInput n w=z := by
    unfold reinInput w restoredBareOfLayer
    dsimp only
    rw [recoverDeletedInput_of_append]
    change (((z.1.1.1,fun j : Fin n => rawClauseAt j.val ⟨n,z.1.1.2⟩),z.1.2),z.2) = z
    have hr : (fun j : Fin n => rawClauseAt j.val ⟨n,z.1.1.2⟩) = z.1.1.2 := by
      funext j
      simp [rawClauseAt,pickCounted,j.isLt]
    rw [hr]
  change reinAt i.val (palmDegree w) w = _
  rw [hn,reinAt,he]
  exact congrArg (fun j => restoredLayerVarWorld n j z)
    (Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt)))

theorem rein_palm (f : ℕ → RootVariableWorld → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ p,physTotal f p ∂wholeStarLaw) = ENNReal.ofReal Boundary.rate *
      ∫⁻ w,addressAverage (fun i y => f i (rein i y)) w ∂rootedClauseWarningLaw := by
  rw [physPalm f hf,edge_uniform_address_unfold
    (F:=fun i y => f i (rein i y)) (fun i => (hf i).comp (rein_m i))]
  congr 1
  apply tsum_congr
  intro n
  let μ := (wholeChildPrior.toMeasure.prod (piReport wholeChildPrior.toMeasure n)).prod wholeStarArm.toMeasure
  have hIntegral :
      (∫⁻ z, ∑ i : Fin (n+1), physRestore f n i z ∂μ) =
      ∫⁻ z, ∑ i : Fin (n+1),
        ∫⁻ r, f i.val (rein i.val (restoredBareOfLayer n z, r))
          ∂clauseLegalMeasure (restoredBareOfLayer n z) ∂μ := by
    apply lintegral_congr
    intro z
    apply Finset.sum_congr rfl
    intro i _
    unfold physRestore
    apply lintegral_congr
    intro r
    exact congrArg (f i.val) (rein_restored n i (z,r)).symm
  exact congrArg (fun v : ℝ≥0∞ =>
    ENNReal.ofReal (Response.ER.poissonMass Boundary.rate n) * (((n+1:ℕ):ℝ≥0∞)⁻¹ * v))
    hIntegral

#print axioms rein_palm
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end
