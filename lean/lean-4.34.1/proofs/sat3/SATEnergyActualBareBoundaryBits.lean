module

public import SATEnergyBareChildReads
public import SATEnergyBoundaryBits
public import SATEnergyActualRootFields
@[expose] public section

/-!
# Actual bare Poisson windows supply the compatible boundary-bit check

Each signed arm uses the literal independently completed ordered
clause slots. Its no-hit mass is exactly the product in the actual field
window. This checks one-step consistency, even when the supplied child
report contains more than its boundary bit.
-/
noncomputable section
open scoped Classical BigOperators
open MeasureTheory Finset Response.ER Response.ER.Probe Response.ER.Pins Response.SATGraph Response.SATModel
namespace Response.SATModel.EnergyBridge

section Arm
variable {Y Z : Type} [Fintype Y] [Fintype Z]

theorem bareArm_mass_for_child_reports
    (p : CountedReport Response.SAT.Input)
    (ℓ : Fin p.1 → Probe.Law Y) (r : Fin p.1 → Probe.Law Z)
    (lf : Y → Prop) (rf : Z → Prop)
    (hℓ : ∀ i,eventMass (ℓ i) lf = (p.2 i).1.val)
    (hr : ∀ i,eventMass (r i) rf = (p.2 i).2.val) :
    eventMass (listedArm (fun i => joint (ℓ i) (fun _ => r i))) (noOppose lf rf) =
      (bareArmValue p).val := by
  rw [actual_noOppArm]
  unfold noOppArm
  simp_rw [hℓ,hr]
  rfl
end Arm

def bareArmMark (p : CountedReport Response.SAT.Input) :
    Probe.Law (Fin p.1 → Bool × Bool) :=
  listedArm (fun i => joint (booleanProbe (p.2 i).1.val (p.2 i).1.property)
    (fun _ => booleanProbe (p.2 i).2.val (p.2 i).2.property))

def neverArmHit {k : ℕ} : (Fin k → Bool × Bool) → Prop := noOppose (· = true) (· = true)

theorem bareArmMark_safe (p : CountedReport Response.SAT.Input) :
    eventMass (bareArmMark p) neverArmHit = (bareArmValue p).val :=
  bareArm_mass_for_child_reports p
    (fun i => booleanProbe (p.2 i).1.val (p.2 i).1.property)
    (fun i => booleanProbe (p.2 i).2.val (p.2 i).2.property) (· = true) (· = true)
    (fun _ => booleanProbe_true _ _) (fun _ => booleanProbe_true _ _)

theorem bareArm_pos_of_interior (p : CountedReport Response.SAT.Input)
    (h : ∀ i,(p.2 i).1.val < 1) : 0 < (bareArmValue p).val := by
  change 0 < ∏ i, (1-(p.2 i).1.val*(p.2 i).2.val)
  apply Finset.prod_pos
  intro i _
  have h₁ := mul_le_of_le_one_right (p.2 i).1.property.1 (p.2 i).2.property.2
  linarith [h i]

theorem actual_window_boundary_bit (w : FieldWindow 1)
    (h : 0 < fieldW (bareArmValue w.1).val (bareArmValue w.2).val) :
    push (rootSelected (bareArmMark w.1) (bareArmMark w.2) neverArmHit neverArmHit)
      (fun z => decide (rootHardFalse neverArmHit neverArmHit z)) =
    booleanProbe (windowField 1 w).val (windowField 1 w).property := by
  refine variableBP_boundary _ _ _ _ _ _ ?_ ?_
  · rw [bareArmMark_safe,bareArmMark_safe]
    rfl
  · rwa [bareArmMark_safe,bareArmMark_safe]

theorem actual_whole_half_boundary_bit (p : WholeHalf) (hp : windowCoherent p)
    (h : ∀ i,(p 1).1.2 i |>.1.val < 1) :
    push (rootSelected (bareArmMark (p 1).1) (bareArmMark (p 1).2) neverArmHit neverArmHit)
      (fun z => decide (rootHardFalse neverArmHit neverArmHit z)) =
    booleanProbe (p 0).val (p 0).property := by
  have hA := bareArm_pos_of_interior (p 1).1 h
  have h' : 0 < fieldW (bareArmValue (p 1).1).val (bareArmValue (p 1).2).val := by
    unfold fieldW
    nlinarith [mul_nonneg (sub_nonneg.mpr (bareArmValue (p 1).1).property.2)
        (bareArmValue (p 1).2).property.1]
  have he := actual_window_boundary_bit (p 1) h'
  have hg := hp 0
  change p 0 = windowField 1 (p 1) at hg
  conv_rhs => rw [hg]
  exact he

#print axioms bareArm_mass_for_child_reports
#print axioms actual_window_boundary_bit
#print axioms actual_whole_half_boundary_bit
end Response.SATModel.EnergyBridge