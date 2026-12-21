module

public import SATEnergyFixedWindowTagLayer
@[expose] public section

/-! A clause has one public type. Its incoming halves and their
independent signs retain the variable-side product law. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

open ReverseReport ReverseReport.Cavity
variable {d : ℕ}

def vPatch (a : VLabel d) := {z | vShape d z = a.2}
theorem vPatch_m (a : VLabel d) : MeasurableSet (vPatch a) :=
  (vShape_m d) (measurableSet_singleton _)

def vGroundBox (a : Fin 3 → VLabel d) :=
  vPatch (a 0) ×ˢ (vPatch (a 1) ×ˢ vPatch (a 2))

def vSignBox (a : Fin 3 → VLabel d) : Set (Fin 3 → Bool) :=
  univ.pi fun j => {(a j).1}

def vCell (a : Fin 3 → VLabel d) :=
  (Prod.fst ⁻¹' vGroundBox a : Set LiteralEdgeWorld) ×ˢ vSignBox a

theorem vGroundBox_m (a : Fin 3 → VLabel d) : MeasurableSet (vGroundBox a) :=
  (vPatch_m _).prod ((vPatch_m _).prod (vPatch_m _))

theorem vCell_m (a : Fin 3 → VLabel d) : MeasurableSet (vCell a) :=
  (measurable_fst (vGroundBox_m a)).prod (MeasurableSet.univ_pi fun _ =>
    measurableSet_singleton _)

theorem vCell_iff (a : Fin 3 → VLabel d) (w : LiteralEdgeWorld × (Fin 3 → Bool)) :
    (fun i => tag false ((actualClauseSignedWord d w).2 i)) = a ↔ w ∈ vCell a := by
  change _ ↔ (vShape d w.1.1.1 = (a 0).2 ∧ vShape d w.1.1.2.1 = (a 1).2 ∧
    vShape d w.1.1.2.2 = (a 2).2) ∧ w.2 ∈ vSignBox a
  constructor
  · intro h
    refine ⟨⟨congrArg Prod.snd (congrFun h (0 : Fin 3)),congrArg Prod.snd (congrFun h (1 : Fin 3)),
      congrArg Prod.snd (congrFun h (2 : Fin 3))⟩,?_⟩
    exact fun i _ => congrArg Prod.fst (congrFun h i)
  · rintro ⟨⟨hu,hv,hw⟩,hs⟩
    funext i
    apply Prod.ext
    · exact hs i (mem_univ i)
    · fin_cases i
      · exact hu
      · exact hv
      · exact hw

theorem vCell_prob (a : Fin 3 → VLabel d) :
    actualClauseSignedWordBase (vCell a) =
      ∏ i, tagMass (d:=d) false (a i) := by
  unfold actualClauseSignedWordBase vCell vSignBox
  rw [Measure.prod_prod,← Measure.map_apply measurable_fst (vGroundBox_m a),
    rootedClauseBare_preserved,Measure.pi_pi]
  simp_rw [incomingV]
  rw [Finset.prod_mul_distrib]
  simp only [Fin.prod_univ_three]
  unfold vGroundBox clauseBareLaw
  rw [Measure.prod_prod,Measure.prod_prod]
  simp only [vPatch,mul_assoc]

theorem tagTriple (a : ∀ n : ℕ, Fin n → Tag d (!true)) (t : PublicType) :
    (∑' w, wordRate d true t w * arrayHit (d:=d) true a ⟨t.1,w⟩) =
    (∑' w, wordRate d true t w * arrayFee (d:=d) true a ⟨t.1,w⟩) := by
  rw [wordRateClause,wordRateClause]
  apply congrArg (fun x : ℝ≥0∞ => ENNReal.ofReal Boundary.density * x)
  let b : Fin 3 → VLabel d := a 3
  have : IsProbabilityMeasure actualClauseSignedWordBase := by
    unfold actualClauseSignedWordBase
    infer_instance
  have h (w) : wordTicket true (actualClauseSignedWord d w) = ⟨3,fun _ => false⟩ := rfl
  by_cases he : (⟨3,fun _ => false⟩ : PublicType) = t
  · simp only [atTicket,h,he,↓reduceIte]
    have hh (w) : arrayHit (d:=d) true a (actualClauseSignedWord d w) =
        (vCell b).indicator (fun _ => (1 : ℝ≥0∞)) w := by
      unfold arrayHit
      split <;> rename_i e
      · have hx := (vCell_iff b w).mp e
        exact (Set.indicator_of_mem hx (fun _ => (1 : ℝ≥0∞))).symm
      · have hx : w ∉ vCell b := fun h => e ((vCell_iff b w).mpr h)
        exact (Set.indicator_of_notMem hx (fun _ => (1 : ℝ≥0∞))).symm
    simp_rw [hh]
    change (∫⁻ w,(vCell b).indicator (1 : LiteralEdgeWorld × (Fin 3 → Bool) → ℝ≥0∞) w
      ∂actualClauseSignedWordBase) = ∫⁻ _w, ∏ i, tagMass (d:=d) false (b i) ∂actualClauseSignedWordBase
    rw [lintegral_indicator_one (vCell_m b),vCell_prob,lintegral_const,measure_univ,mul_one]
  · simp only [atTicket,h,he,↓reduceIte]

#print axioms tagTriple
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end
