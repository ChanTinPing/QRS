module

public import SATEnergyActualPhysicalTape
@[expose] public section

/-!
# Explicit atom weights for the physical finite BP report

No abstract conditional distribution is needed to compute an atom: an
incompatible or wrongly tagged report has zero weight, and a compatible
one multiplies the original child weights and divides by the actual
compatibility normalizer. This is the formula needed for a common
countable coding and measurable conditional weights.
-/
noncomputable section
open scoped Classical BigOperators
open Finset Response.ER Response.ER.Probe Response.ER.Pins Response.SATGraph
namespace Response.SATModel.EnergyBridge

theorem tagged_push_weight {X B : Type} [Fintype X] [Fintype B]
    (p : Probe.Law X) (tag : X → B) (x : X) (b : B) :
    (push p (fun y => (tag y,y))).w (b,x) =
      if tag x = b then p.w x else 0 := by
  have he (y : X) : (tag y,y) = (b,x) ↔ y=x ∧ tag x=b := by
    constructor
    · intro h
      have hx : y=x := congrArg Prod.snd h
      exact ⟨hx,(congrArg tag hx.symm).trans (congrArg Prod.fst h)⟩
    · rintro ⟨rfl,h⟩
      exact Prod.ext h rfl
  unfold push mix atom avg
  simp only [he]
  by_cases h : tag x = b <;> simp [h,mul_ite]

theorem selected_tagged_weight {X B : Type} [Fintype X] [Fintype B]
    (p : Probe.Law X) (P : X → Prop) (tag : X → B) (x : X) (b : B)
    (h : 0 < eventMass p P) :
    (push (after p (keep P)) (fun y => (tag y,y))).w (b,x) =
      if tag x=b ∧ P x then p.w x / eventMass p P else 0 := by
  rw [tagged_push_weight]
  unfold eventMass at h ⊢
  rw [after,dite_eq_left h]
  by_cases ht : tag x=b <;> by_cases hc : P x <;> simp [ht,hc,keep,div_eq_mul_inv]

theorem physicalArmTapeLaw_weight (d : ℕ) (p : WholeHalf) (q : PerChildLaws d p)
    (s : Bool) (t : PhysicalArmTape d p s) :
    (physicalArmTapeLaw d p q s).w t =
      ∏ i,(q s i false).w (t i).1 * (q s i true).w (t i).2 := rfl

theorem physicalTapeStep_weight
    (d : ℕ) (p : WholeHalf) (q : PerChildLaws d p)
    (hi : halfInterior p)
    (h : ∀ s i b,eventMass (q s i b) (fun v => physicalTapeBit d (actualChild p s i b) v = true) =
        (actualChild p s i b 0).val)
    (left : PhysicalArmTape d p true) (right : PhysicalArmTape d p false) (b : Bool) :
    (physicalTapeStep d p q).w (b,left,right) =
    if b = decide (rootHardFalse (physicalArmSafe d p true) (physicalArmSafe d p false) (left,right)) ∧
      rootCompatible (physicalArmSafe d p true) (physicalArmSafe d p false) (left,right) then
      ((∏ i,(q true i false).w (left i).1*(q true i true).w (left i).2) *
        (∏ i,(q false i false).w (right i).1*(q false i true).w (right i).2)) /
        fieldW (bareArmValue (actualArm p true)).val (bareArmValue (actualArm p false)).val
    else 0 := by
  let raw := joint (physicalArmTapeLaw d p q true) (fun _ => physicalArmTapeLaw d p q false)
  let valid := rootCompatible (physicalArmSafe d p true) (physicalArmSafe d p false)
  let tag := fun v => decide (rootHardFalse (physicalArmSafe d p true) (physicalArmSafe d p false) v)
  have hL := physicalArmTape_mass d p q true (h true)
  have hR := physicalArmTape_mass d p q false (h false)
  have hn : eventMass raw valid =
      fieldW (bareArmValue (actualArm p true)).val (bareArmValue (actualArm p false)).val := by
    unfold raw valid
    rw [rootCompatible_mass,hL,hR]
  have hp : 0 < eventMass raw valid := by
    rw [hn]
    have ha := bareArm_pos_of_interior (actualArm p true) (actualArm_interior hi true)
    unfold fieldW
    nlinarith [mul_nonneg (sub_nonneg.mpr (bareArmValue (actualArm p true)).property.2)
        (bareArmValue (actualArm p false)).property.1]
  change (push (after raw (keep valid)) (fun z => (tag z,z))).w (b,left,right) = _
  rw [selected_tagged_weight raw valid tag _ _ hp,hn]
  unfold raw tag valid
  have hraw : (joint (physicalArmTapeLaw d p q true) (fun _ => physicalArmTapeLaw d p q false)).w (left,right) =
      (physicalArmTapeLaw d p q true).w left * (physicalArmTapeLaw d p q false).w right := rfl
  rw [hraw,physicalArmTapeLaw_weight,physicalArmTapeLaw_weight]
  simp only [eq_comm]

#print axioms tagged_push_weight
#print axioms selected_tagged_weight
#print axioms physicalTapeStep_weight
end Response.SATModel.EnergyBridge