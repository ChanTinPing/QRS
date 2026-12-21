module

public import SATEnergyActualPhysicalTape
public import SATEnergyCompatibleEdge
public import SATEnergyWholeWarnings
@[expose] public section

/-!
# Actual warning laws project under erasing the last physical generation

The same ordered occurrences and each retained bit survive. Root
compatibility is checked from those retained bits, so selection and
projection commute. The first step is the independently checked
actual boundary bit equation, not a projectivity assumption.
-/
noncomputable section
open scoped Classical
open MeasureTheory Response.ER Response.ER.Pins Response.SATGraph
namespace Response.SATModel.EnergyBridge

def dropPhysicalTape : (d : ℕ) → (p : WholeHalf) → PhysicalTape (d+1) p → PhysicalTape d p
  | 0,_,v => v.1
  | n+1,p,v => (v.1,
    fun i => (dropPhysicalTape n (actualChild p true i false) (v.2.1 i).1,
      dropPhysicalTape n (actualChild p true i true) (v.2.1 i).2),
    fun i => (dropPhysicalTape n (actualChild p false i false) (v.2.2 i).1,
      dropPhysicalTape n (actualChild p false i true) (v.2.2 i).2))

theorem physicalTapeBit_drop (d : ℕ) (p : WholeHalf) (v : PhysicalTape (d+1) p) :
    physicalTapeBit d p (dropPhysicalTape d p v) = physicalTapeBit (d+1) p v := by
  cases d <;> rfl

def dropPhysicalArm (d : ℕ) (p : WholeHalf) (s : Bool)
    (t : PhysicalArmTape (d+1) p s) : PhysicalArmTape d p s :=
  fun i => Prod.map (dropPhysicalTape d (actualChild p s i false))
    (dropPhysicalTape d (actualChild p s i true)) (t i)

theorem physicalArmSafe_drop (d : ℕ) (p : WholeHalf) (s : Bool) (t : PhysicalArmTape (d+1) p s) :
    physicalArmSafe d p s (dropPhysicalArm d p s t) = physicalArmSafe (d+1) p s t := by
  have he (i : Fin (actualArm p s).1) :
      childHit d p s i ((dropPhysicalArm d p s t) i) = childHit (d+1) p s i (t i) := by
    change ((physicalTapeBit d (actualChild p s i false)
      (dropPhysicalTape d (actualChild p s i false) (t i).1) = true) ∧
      (physicalTapeBit d (actualChild p s i true)
      (dropPhysicalTape d (actualChild p s i true) (t i).2) = true)) = _
    rw [physicalTapeBit_drop,physicalTapeBit_drop]
    rfl
  unfold physicalArmSafe
  simp_rw [he]

def projectPhysicalChildren (d : ℕ) (p : WholeHalf) (q : PerChildLaws (d+1) p) :
    PerChildLaws d p :=
  fun s i b => push (q s i b) (dropPhysicalTape d (actualChild p s i b))

theorem physicalArmTapeLaw_drop (d : ℕ) (p : WholeHalf) (q : PerChildLaws (d+1) p) (s : Bool) :
    push (physicalArmTapeLaw (d+1) p q s) (dropPhysicalArm d p s) =
      physicalArmTapeLaw d p (projectPhysicalChildren d p q) s := by
  unfold physicalArmTapeLaw
  rw [show push (dependentReports fun i => joint (q s i false) (fun _ => q s i true))
    (dropPhysicalArm d p s) = _ from dependentReports_project
    (fun i => joint (q s i false) (fun _ => q s i true)) (fun i =>
      Prod.map (dropPhysicalTape d (actualChild p s i false)) (dropPhysicalTape d (actualChild p s i true)))]
  simp_rw [joint_push_two,projectPhysicalChildren]

theorem physicalTapeStep_drop (d : ℕ) (p : WholeHalf) (q : PerChildLaws (d+1) p) :
    push (physicalTapeStep (d+1) p q) (dropPhysicalTape (d+1) p) =
      physicalTapeStep d p (projectPhysicalChildren d p q) := by
  let drop := Prod.map (dropPhysicalArm d p true) (dropPhysicalArm d p false)
  let goodBig := rootCompatible (physicalArmSafe (d+1) p true) (physicalArmSafe (d+1) p false)
  let goodSmall := rootCompatible (physicalArmSafe d p true) (physicalArmSafe d p false)
  let putBig := fun z : PhysicalArmTape (d+1) p true × PhysicalArmTape (d+1) p false =>
    (decide (rootHardFalse (physicalArmSafe (d+1) p true) (physicalArmSafe (d+1) p false) z),z)
  let putSmall := fun z : PhysicalArmTape d p true × PhysicalArmTape d p false =>
    (decide (rootHardFalse (physicalArmSafe d p true) (physicalArmSafe d p false) z),z)
  have hgood : goodBig = (fun z => goodSmall (drop z)) := by
    funext z
    change (physicalArmSafe (d+1) p true z.1 ∨ physicalArmSafe (d+1) p false z.2) =
      (physicalArmSafe d p true (dropPhysicalArm d p true z.1) ∨
        physicalArmSafe d p false (dropPhysicalArm d p false z.2))
    rw [physicalArmSafe_drop,physicalArmSafe_drop]
  have hput (z : PhysicalArmTape (d+1) p true × PhysicalArmTape (d+1) p false) :
      dropPhysicalTape (d+1) p (putBig z) = putSmall (drop z) := by
    apply Prod.ext
    · change decide (rootHardFalse (physicalArmSafe (d+1) p true) (physicalArmSafe (d+1) p false) z) =
        decide (rootHardFalse (physicalArmSafe d p true) (physicalArmSafe d p false)
          (dropPhysicalArm d p true z.1,dropPhysicalArm d p false z.2))
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      change (¬physicalArmSafe (d+1) p true z.1 ∧ physicalArmSafe (d+1) p false z.2) ↔
        (¬physicalArmSafe d p true (dropPhysicalArm d p true z.1) ∧
          physicalArmSafe d p false (dropPhysicalArm d p false z.2))
      rw [physicalArmSafe_drop,physicalArmSafe_drop]
    · rfl
  let rawBig := joint (physicalArmTapeLaw (d+1) p q true) (fun _ => physicalArmTapeLaw (d+1) p q false)
  let rawSmall := joint (physicalArmTapeLaw d p (projectPhysicalChildren d p q) true)
    (fun _ => physicalArmTapeLaw d p (projectPhysicalChildren d p q) false)
  have hraw : push rawBig drop = rawSmall := by
    unfold rawBig rawSmall drop
    rw [joint_push_two,physicalArmTapeLaw_drop,physicalArmTapeLaw_drop]
  change push (push (after rawBig (keep goodBig)) putBig) (dropPhysicalTape (d+1) p) =
    push (after rawSmall (keep goodSmall)) putSmall
  have hpush (P : Probe.Law (PhysicalArmTape (d+1) p true × PhysicalArmTape (d+1) p false)) :
      push (push P putBig) (dropPhysicalTape (d+1) p) = push (push P drop) putSmall := by
    apply law_ext
    intro f
    simp only [avg_push,hput]
  rw [hpush,hgood,select_push,hraw]

theorem physicalTapeLaw_projective (p : WholeHalf) (hp : windowCoherent p) (hi : halfInterior p) (d : ℕ) :
    push (physicalTapeLaw (d+1) p) (dropPhysicalTape d p) = physicalTapeLaw d p := by
  induction d generalizing p with
  | zero =>
    exact physicalTapeStep_bit 0 p _ hp hi (fun s i b => physicalTapeLaw_bit_mass 0 (actualChild p s i b)
      (wholeChild_coherent (s,i.val,b) hp) (actualChild_interior hi s i b))
  | succ d ih =>
    change push (physicalTapeStep (d+1) p (fun s i b => physicalTapeLaw (d+1) (actualChild p s i b)))
      (dropPhysicalTape (d+1) p) = _
    rw [physicalTapeStep_drop]
    unfold projectPhysicalChildren
    simp_rw [show ∀ s i b, push (physicalTapeLaw (d+1) (actualChild p s i b))
        (dropPhysicalTape d (actualChild p s i b)) = physicalTapeLaw d (actualChild p s i b) from
      fun s i b => ih _ (wholeChild_coherent (s,i.val,b) hp) (actualChild_interior hi s i b)]
    rfl

instance (d : ℕ) (p : WholeHalf) : Nonempty (PhysicalTape d p) := by
  induction d generalizing p with
  | zero => exact ⟨false⟩
  | succ d ih =>
    exact ⟨false,fun i => (Classical.choice (ih (actualChild p true i false)),
      Classical.choice (ih (actualChild p true i true))),
      fun i => (Classical.choice (ih (actualChild p false i false)),
        Classical.choice (ih (actualChild p false i true)))⟩

/-- Give the dependent, finite record its own unambiguous discrete space. -/
structure TapeRecord (d : ℕ) (p : WholeHalf) where
  data : PhysicalTape d p

instance (d : ℕ) (p : WholeHalf) : Fintype (TapeRecord d p) :=
  Fintype.ofEquiv (PhysicalTape d p) ⟨TapeRecord.mk,TapeRecord.data,fun _ => rfl,fun _ => rfl⟩

instance (d : ℕ) (p : WholeHalf) : Nonempty (TapeRecord d p) :=
  ⟨⟨Classical.choice inferInstance⟩⟩

instance (d : ℕ) (p : WholeHalf) : MeasurableSpace (TapeRecord d p) := ⊤

instance (d : ℕ) (p : WholeHalf) : DiscreteMeasurableSpace (TapeRecord d p) :=
  ⟨fun _ => trivial⟩

def dropTapeRecord (d : ℕ) (p : WholeHalf) (v : TapeRecord (d+1) p) : TapeRecord d p :=
  ⟨dropPhysicalTape d p v.data⟩

def codeTapeLaw (d : ℕ) (p : WholeHalf) : Probe.Law (TapeRecord d p) :=
  push (physicalTapeLaw d p) TapeRecord.mk

theorem codeTapeLaw_drop (d : ℕ) (p : WholeHalf) (hp : windowCoherent p) (hi : halfInterior p) :
    push (codeTapeLaw (d+1) p) (dropTapeRecord d p) = codeTapeLaw d p := by
  apply law_ext
  intro f
  unfold codeTapeLaw
  rw [avg_push,avg_push,avg_push]
  have h := congrArg (fun ν => Probe.avg ν (fun v : PhysicalTape d p => f ⟨v⟩))
    (physicalTapeLaw_projective p hp hi d)
  rw [avg_push] at h
  exact h

def physicalTapeMeasure (p : WholeHalf) (d : ℕ) : Measure (TapeRecord d p) :=
  probeMeasure (codeTapeLaw d p)

instance (p : WholeHalf) (d : ℕ) : IsProbabilityMeasure (physicalTapeMeasure p d) := by
  unfold physicalTapeMeasure
  infer_instance

def physicalWarningTrajectory (p : WholeHalf) : Measure ((d : ℕ) → TapeRecord d p) :=
  projectiveTrajectory (physicalTapeMeasure p) (fun d => dropTapeRecord d p)

theorem physicalWarningTrajectory_actual (p : WholeHalf) (hp : windowCoherent p)
    (hi : halfInterior p) :
    (∀ d,Measure.map (fun v : (d : ℕ) → TapeRecord d p => v d) (physicalWarningTrajectory p) =
      physicalTapeMeasure p d) ∧
    (∀ᵐ v ∂physicalWarningTrajectory p,∀ d,v d = dropTapeRecord d p (v (d+1))) := by
  have hproj (d : ℕ) : Measure.map (dropTapeRecord d p) (physicalTapeMeasure p (d+1)) =
      physicalTapeMeasure p d := by
    unfold physicalTapeMeasure
    rw [probeMeasure_push,codeTapeLaw_drop d p hp hi]
  exact ⟨all_window_marginals (physicalTapeMeasure p) (fun d => dropTapeRecord d p) (fun _ => Measurable.of_discrete) hproj,
    all_windows_cohere (physicalTapeMeasure p) (fun d => dropTapeRecord d p) (fun _ => Measurable.of_discrete) hproj⟩

#print axioms physicalArmTapeLaw_drop
#print axioms physicalTapeStep_drop
#print axioms physicalTapeLaw_projective
#print axioms physicalWarningTrajectory_actual
end Response.SATModel.EnergyBridge