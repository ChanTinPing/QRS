module

public import SATEnergyTrueWindowMarkStep
@[expose] public section

/-! In the actual two-arm sample, every leave-one-out slot writes the
same parent report. Therefore an arbitrary root weight can be factored
after summing the physical marked slots, even on null boundary tuples. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory Set Finset Response.ER Response.SAT
namespace Response.SATModel.EnergyBridge

variable {X : Type}

def actualRootOfArms (f : X→UnitInterval) (p : PhysicalArmPacket X×PhysicalArmPacket X) : UnitInterval :=
  Response.SAT.report (fieldArmRead f p.1) (fieldArmRead f p.2)

theorem arm_restores_mark_first (f : X→UnitInterval) {n : ℕ} (a : Fin (n+1)→X×X) (j : Fin (n+1)) :
    attackedArm (fieldArmRead f ⟨n,Fin.removeNth j a⟩) (f (a j).2) (f (a j).1) =
      fieldArmRead f ⟨n+1,a⟩ := by
  let p := fun i : Fin (n+1) => (f (a i).1,f (a i).2)
  have h := physicalArmApart_patch j p (p j)
  have hu : Function.update p j (p j)=p := by
    funext i
    by_cases hi : i=j
    · subst i
      simp
    · exact Function.update_of_ne hi _ _
  rw [hu,physicalArmApart_remove] at h
  exact h.symm

theorem arm_restores_mark_second (f : X→UnitInterval) {n : ℕ} (a : Fin (n+1)→X×X) (j : Fin (n+1)) :
    attackedArm (fieldArmRead f ⟨n,Fin.removeNth j a⟩) (f (a j).1) (f (a j).2) =
      fieldArmRead f ⟨n+1,a⟩ := by
  rw [← arm_restores_mark_first f a j]
  apply Subtype.ext
  change _*(1-(f (a j).2).val*(f (a j).1).val) =
    _*(1-(f (a j).1).val*(f (a j).2).val)
  ring

theorem marked_weight_pull_out (f : X→UnitInterval) (B : X→ℝ≥0∞)
    (negative : Bool) (H : UnitInterval→ℝ≥0∞)
    (p q : PhysicalArmPacket X) :
    sideMarkedRead (weightedSlotBoth f B negative H) (p,q) =
      sideMarkedRead (weightedSlotBoth f B negative (fun _ => 1)) (p,q) *
        H (actualRootOfArms f (if negative then (q,p) else (p,q))) := by
  obtain ⟨n,a⟩ := p
  cases n with
  | zero => simp [sideMarkedRead,countedMark]
  | succ n =>
    unfold sideMarkedRead countedMark
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    have h1 : physicalMarkedReport negative (f (a j).1) (f (a j).2,
      fieldArmRead f ⟨n,Fin.removeNth j a⟩,fieldArmRead f q) =
        actualRootOfArms f (if negative then (q,⟨n+1,a⟩) else (⟨n+1,a⟩,q)) := by
      cases negative <;> simp [physicalMarkedReport,actualRootOfArms,arm_restores_mark_first]
    have h2 : physicalMarkedReport negative (f (a j).2) (f (a j).1,
      fieldArmRead f ⟨n,Fin.removeNth j a⟩,fieldArmRead f q) =
        actualRootOfArms f (if negative then (q,⟨n+1,a⟩) else (⟨n+1,a⟩,q)) := by
      cases negative <;> simp [physicalMarkedReport,actualRootOfArms,arm_restores_mark_second]
    simp only [weightedSlotBoth,weightedSlotOne,actualWeightedSlot,Prod.swap,mul_one,
      h1,h2,add_mul,mul_assoc]

theorem bothSigned_weight_pull_out (f : X→UnitInterval) (B : X→ℝ≥0∞) (H : UnitInterval→ℝ≥0∞)
    (p : PhysicalArmPacket X×PhysicalArmPacket X) :
    bothSignedMarkedRead f B H p =
      bothSignedMarkedRead f B (fun _ => 1) p * H (actualRootOfArms f p) := by
  obtain ⟨p,q⟩ := p
  unfold bothSignedMarkedRead
  rw [show (p,q).swap=(q,p) from rfl,
    marked_weight_pull_out f B false H p q,marked_weight_pull_out f B true H q p]
  simp [add_mul]

theorem trueLeafSlopeStep {n : ℕ} {H : UnitInterval→ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ p,trueLeafSlopeMass (n+1) p * H (windowField (n+1) p) ∂(bareWindowLaw (n+1)).toMeasure) =
      ∫⁻ w,trueLeafSlopeMass n w * ennActualSquaredStep Response.SATModel.Boundary.prior
        Response.SATModel.Boundary.rate H (windowField n w) ∂(bareWindowLaw n).toMeasure := by
  have he (w : FieldWindow (n+1)) : bothSignedMarkedRead (windowField n) (trueLeafSlopeMass n) H w =
      trueLeafSlopeMass (n+1) w * H (windowField (n+1) w) := bothSigned_weight_pull_out _ _ _ w
  simp_rw [← he]
  exact true_window_marked_step hH

def trueENNIter (H : UnitInterval→ℝ≥0∞) : ℕ → UnitInterval→ℝ≥0∞
  | 0 => H
  | n+1 => trueENNIter (ennActualSquaredStep Response.SATModel.Boundary.prior Response.SATModel.Boundary.rate H) n

theorem trueENNIter_measurable (H : UnitInterval→ℝ≥0∞) (hH : Measurable H) (n : ℕ) :
    Measurable (trueENNIter H n) := by
  induction n generalizing H with
  | zero => exact hH
  | succ n ih => exact ih _ (ennActualSquaredStep_measurable _ _ _ hH)

theorem trueLeafSlopeMoment (H : UnitInterval→ℝ≥0∞) (hH : Measurable H) (n : ℕ) :
    (∫⁻ p,trueLeafSlopeMass n p*H (windowField n p) ∂(bareWindowLaw n).toMeasure) =
      ∫⁻ x,trueENNIter H n x ∂Response.SATModel.Boundary.prior.toMeasure := by
  induction n generalizing H with
  | zero => simp [trueLeafSlopeMass,trueENNIter,windowField,bareWindowLaw]
  | succ n ih =>
    rw [trueLeafSlopeStep hH,ih _ (ennActualSquaredStep_measurable _ _ _ hH)]
    rfl

#print axioms marked_weight_pull_out
#print axioms trueLeafSlopeStep
#print axioms trueLeafSlopeMoment
end Response.SATModel.EnergyBridge
