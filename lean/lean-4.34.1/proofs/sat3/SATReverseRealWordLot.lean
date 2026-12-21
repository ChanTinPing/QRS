module

public import SATReverseDecisionLottery
public import SATReverseOraclePort
@[expose] public section

/-! XXVI (9): scored experiments for product moments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER


variable {d : ℕ} {Γ : SignedReports d}

def lot (d : ℕ) := ENNReal.ofReal Boundary.density • (actualClauseSignedWordBase.map (ink d))

instance actual_prob : IsProbabilityMeasure actualClauseSignedWordBase := by
  unfold actualClauseSignedWordBase
  infer_instance

instance lot_finite (d : ℕ) : IsFiniteMeasure (lot d) := by
  constructor
  rw [lot,_root_.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem lot_value (d : ℕ) {g : Triple d→ℝ} :
    (∫ r,g r ∂lot d) = Boundary.density * ∫ w,g (ink d w) ∂actualClauseSignedWordBase := by
  rw [lot,integral_smul_measure,ENNReal.toReal_ofReal Boundary.density_pos.le,smul_eq_mul,
    integral_map (ink_meas d).aemeasurable (measurable_of_countable g).aestronglyMeasurable]

theorem lot_mass (r : Triple d) :
    lot d {r} = wordRate d true ⟨3,fun _=>false⟩ r := by
  rw [wordRate,ite_eq_left (show publicSigns true (⟨3,r⟩ : CountedReport (Letter d)) = fun _=>false from rfl)]
  let _ : MeasurableSingletonClass (CountedReport (Letter d)) := countedReport_singleton
  change _ = actualClauseSignedWordLaw d {⟨3,r⟩}
  rw [lot,actualClauseSignedWordLaw,_root_.smul_apply,_root_.smul_apply,
    Measure.map_apply (ink_meas d) (measurableSet_singleton _),
    Measure.map_apply (actualClauseSignedWord_measurable d) (measurableSet_singleton _)]
  have he : ink d ⁻¹' {r} = actualClauseSignedWord d ⁻¹' {⟨3,r⟩} := by
    ext w
    change ink d w = r ↔ Sigma.mk 3 (ink d w) = (⟨3,r⟩ : CountedReport (Letter d))
    simp
  rw [he]

theorem lot_live (r : Triple d) (h : lot d {r} ≠ 0) (i : Fin 3) : Live (r i) := by
  let W := nativeLiteralWordSides d
  change W.ports {r i} ≠ 0
  rw [←W.same true]
  intro hz
  apply h
  rw [lot_mass,wordRate,ite_eq_left (show publicSigns true (⟨3,r⟩ : CountedReport (Letter d))=fun _=>false from rfl)]
  exact le_antisymm ((wordMass_le_actualSocket (W.law true) ⟨3,r⟩ i).trans_eq hz) bot_le

def array (h : CountableFixed d Γ) (i : Fin 3) (r : Triple d) :=
  Measure.pi (fun k : OtherSlots i=>(h.reply false (r k.val) : Measure (Output d)))

instance array_prob (h : CountableFixed d Γ) (i : Fin 3) (r : Triple d) :
    IsProbabilityMeasure (array h i r) := by unfold array;infer_instance

theorem array_eq (h : CountableFixed d Γ) (i : Fin 3) (r : Triple d) (hr : lot d {r} ≠ 0) :
    array h i r = tiltedInputs Γ true ⟨⟨3,r⟩,i⟩ :=
  congrArg (fun P : OtherSlots i → Measure (Output d)=>Measure.pi P)
    (funext fun k=>h.reply_live _ (lot_live r hr k.val))

theorem row_tickets (h : CountableFixed d Γ) (i : Fin 3) (w : Letter d→ℝ) :
    row Γ true (fun _=>false) i (fun a=>ENNReal.ofReal (w a)) =
      tickets (lot d) (array h i) (fun r=>w (r i)) := by
  unfold row tickets
  congr 1
  funext r
  rw [←lot_mass]
  by_cases hr : lot d {r}=0
  · simp [hr]
  · rw [array_eq h i r hr]

#print axioms lot_live
#print axioms row_tickets
end Response.SATModel.ReverseReport.Cavity
