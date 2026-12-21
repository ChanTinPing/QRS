module

public import SATReverseReportPair
public import SATReverseTiltedDisintegration
@[expose] public section

/-! XXVI (9): scored experiments for product moments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER


variable {d : ℕ}

abbrev Shape (d : ℕ) := BareShape d × BareShape d
abbrev Surface (d : ℕ) := Shape d × (Bool × Bool) × Bool × Bool
abbrev Triple (d : ℕ) := Fin 3 → Letter d

def ink (d : ℕ) (w : SignedClauseWorld) : Triple d :=
  fun i=>signedActualEdgeReport d (literalClauseFront i w.1,w.2 i)

theorem ink_meas (d : ℕ) : Measurable (ink d) := by
  exact Measurable.of_eval fun i=>(signedActualEdgeReport_measurable d).comp
    (((literalFront_rooted_preserving i).measurable.comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))

def face (i : Fin 3) (w : Triple d) : Surface d :=
  let a := w (i.succAbove 0)
  let b := w (i.succAbove 1)
  ((edgeLastClause d (w i).2).1,(a.1,b.1),a.2.2.1,b.2.2.1)

def plate (d : ℕ) (p : ClauseRecord) (s : Bool × Bool) : Surface d :=
  ((actualShapeReport d p.1.1,actualShapeReport d p.1.2),s,rootWarning p.2.1,rootWarning p.2.2)

theorem plate_meas (d : ℕ) : Measurable (Function.uncurry (plate d)) :=
  ((measurable_fst.comp (literalClauseLabel_measurable d)).comp measurable_fst).prodMk
    (measurable_snd.prodMk ((rootWarning_measurable.comp
      (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk
      (rootWarning_measurable.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))))

theorem ink_face (d : ℕ) (i : Fin 3) (w : SignedClauseWorld) :
    face i (ink d w) = plate d (bipartiteSplit (literalClauseFront i w.1)).2
      (w.2 (i.succAbove 0),w.2 (i.succAbove 1)) := by
  fin_cases i <;> rfl

theorem ink_signal (d : ℕ) (i : Fin 3) (w : SignedClauseWorld) :
    (ink d w i).2.2.2 =
      ((ink d w (i.succAbove 0)).2.2.1 && (ink d w (i.succAbove 1)).2.2.1) := by
  fin_cases i <;> rfl

theorem ink_shapes (d : ℕ) (i : Fin 3) (w : SignedClauseWorld) :
    (edgeLastClause d (ink d w i).2).1 =
      ((edgeLastVariable d (ink d w (i.succAbove 0)).2).1,
        (edgeLastVariable d (ink d w (i.succAbove 1)).2).1) := by
  fin_cases i <;> rfl

def signs := probeMeasure fairBitLaw
def signPair := signs.prod signs

theorem signs_preserving (i : Fin 3) :
    MeasurePreserving (fun z : Fin 3→Bool=>(z (i.succAbove 0),z (i.succAbove 1)))
      (Measure.pi (fun _=>probeMeasure fairBitLaw)) signPair := by
  have hu := measurePreserving_piFinSuccAbove (fun _ : Fin 3=>probeMeasure fairBitLaw) i
  have hs := measurePreserving_piFinTwo (fun _ : Fin 2=>probeMeasure fairBitLaw)
  have hv := measurePreserving_snd.comp hu
  exact hs.comp hv

#print axioms ink_face
#print axioms signs_preserving
end Response.SATModel.ReverseReport.Cavity
