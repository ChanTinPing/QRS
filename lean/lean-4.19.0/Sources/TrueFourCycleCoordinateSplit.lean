module

public import TrueFourCyclePhysicalConservation
@[expose] public section

/-! Decompose the one genuine iid roster into one identifiable raw
clock and its full complement.  The map is a measurable equivalence,
so this also transports arbitrary correlated scan observables. -/
namespace JSP960.TrueFourCycle
open TerminalInvariants RemovalProcess RemovalTerminalLaw MeasureTheory Filter Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def gateAwayEquiv (S : Finset Offer) (T : Offer) :
    {i : S // i.val ≠ T} ≃ ↥(S.erase T) where
  toFun i := ⟨i.val.val,Finset.mem_erase.mpr ⟨i.prop,i.val.prop⟩⟩
  invFun i := ⟨⟨i.val,(Finset.mem_erase.mp i.prop).2⟩,(Finset.mem_erase.mp i.prop).1⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

abbrev AtGateCoordinate (S : Finset Offer) (T : Offer) := {i : S // ¬i.val ≠ T}

abbrev atGateCoordinateUnique (S : Finset Offer) (T : Offer) (hT : T ∈ S) :
    Unique (AtGateCoordinate S T) where
  default := ⟨⟨T,hT⟩,by simp⟩
  uniq i := by
    apply Subtype.ext
    apply Subtype.ext
    exact not_not.mp i.prop

/-- Split a physical offer tape into the coordinates other than T and
the one coordinate T. This does not condition on any graph event. -/
def splitGateCoordinate (S : Finset Offer) (T : Offer) (hT : T ∈ S) :
    (S → ℝ) ≃ᵐ ((↥(S.erase T) → ℝ) × ℝ) :=
  letI := atGateCoordinateUnique S T hT
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : S => ℝ) (fun i => i.val ≠ T)).trans
    ((MeasurableEquiv.piCongrLeft (fun _ : ↥(S.erase T) => ℝ) (gateAwayEquiv S T)).prodCongr
      (MeasurableEquiv.funUnique (AtGateCoordinate S T) ℝ))

theorem splitGateCoordinate_apply (S : Finset Offer) (T : Offer) (hT : T ∈ S)
    (x : S → ℝ) :
    splitGateCoordinate S T hT x =
      (fun i => x ⟨i.val,(Finset.mem_erase.mp i.prop).2⟩, x ⟨T,hT⟩) := by
  rfl

theorem measurePreserving_splitGateCoordinate (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (S : Finset Offer) (T : Offer) (hT : T ∈ S) :
    MeasurePreserving (splitGateCoordinate S T hT)
      (PriorityClockLaw.clockMeasure μ) ((PriorityClockLaw.clockMeasure μ).prod μ) := by
  let := atGateCoordinateUnique S T hT
  let : Fintype (AtGateCoordinate S T) := Subtype.fintype _
  have hTwo :
      MeasurePreserving (MeasurableEquiv.funUnique (AtGateCoordinate S T) ℝ)
        (@Measure.pi (AtGateCoordinate S T) (fun _ => ℝ) (Subtype.fintype _)
          (fun _ => inferInstance) (fun _ => μ)) μ := by
    rw [show (Subtype.fintype (fun i : S => ¬i.val ≠ T)) =
      (Unique.fintype : Fintype (AtGateCoordinate S T)) from Subsingleton.elim _ _]
    exact measurePreserving_funUnique μ (AtGateCoordinate S T)
  exact ((measurePreserving_piCongrLeft (fun _ : ↥(S.erase T) => μ) (gateAwayEquiv S T)).prod
    hTwo).comp (measurePreserving_piEquivPiSubtypeProd (fun _ : S => μ) (fun i => i.val ≠ T))

theorem gateClock_split_eq (S : Finset Offer) (T : Offer) (hT : T ∈ S)
    (x : S → ℝ) (u : Offer) (hu : u ∈ S) :
    gateClock (rosterClock (S.erase T) (splitGateCoordinate S T hT x).1)
        T (splitGateCoordinate S T hT x).2 u =
      rosterClock S x u := by
  rw [splitGateCoordinate_apply]
  by_cases h : u = T
  · subst u
    simp [gateClock,rosterClock,hT]
  · have hn : u ∈ S.erase T := Finset.mem_erase.mpr ⟨h,hu⟩
    simp [gateClock,h,rosterClock,hn,hu]

end
end JSP960.TrueFourCycle
