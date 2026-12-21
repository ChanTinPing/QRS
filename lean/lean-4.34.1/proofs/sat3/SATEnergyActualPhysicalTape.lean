module

public import SATEnergyActualTreeBoundary
public import SATEnergyProjectiveWarnings
@[expose] public section

/-!
# Actual finite warning laws on the physical variable-depth tree

A child coordinate is not a common fake alphabet: it is its own
finite tape whose shape is determined by that physical bare half.
Each root is glued using exactly the two ordered lists of paired
warning branches. All depths have the literal stationary field as
their outgoing bit law.
-/
noncomputable section
open scoped Classical BigOperators
open Finset Response.ER Response.ER.Probe Response.ER.Pins Response.SATGraph Response.SATModel
namespace Response.SATModel.EnergyBridge

def actualArm (p : WholeHalf) (s : Bool) : CountedReport Response.SAT.Input :=
  if s then (p 1).1 else (p 1).2

def actualChild (p : WholeHalf) (s : Bool) (i : Fin (actualArm p s).1) (b : Bool) :=
  wholeChild (s,i.val,b) p

theorem actualChild_zero (p : WholeHalf) (s : Bool) (i : Fin (actualArm p s).1) (b : Bool) :
    actualChild p s i b 0 = if b then ((actualArm p s).2 i).2 else ((actualArm p s).2 i).1 := by
  unfold actualChild wholeChild belowRoot
  change pickCounted (phantomWindow 0) i.val b (actualArm p s) = _
  simp [pickCounted,i.isLt]

def halfInterior (p : WholeHalf) : Prop :=
  ∀ a : List HalfAddress,((walkHalves p a) 0).val < 1

theorem actualChild_interior {p : WholeHalf} (h : halfInterior p)
    (s : Bool) (i : Fin (actualArm p s).1) (b : Bool) : halfInterior (actualChild p s i b) :=
  fun a => h ((s,i.val,b)::a)

theorem actualArm_interior {p : WholeHalf} (h : halfInterior p) (s : Bool)
    (i : Fin (actualArm p s).1) : ((actualArm p s).2 i).1.val < 1 := by
  have hh := h [(s,i.val,false)]
  change (actualChild p s i false 0).val < 1 at hh
  simpa [actualChild_zero] using hh

@[reducible] def PhysicalTape : ℕ → WholeHalf → Type
  | 0,_ => Bool
  | d+1,p => Bool ×
      ((i : Fin (actualArm p true).1) →
        PhysicalTape d (actualChild p true i false) × PhysicalTape d (actualChild p true i true)) ×
      ((i : Fin (actualArm p false).1) →
        PhysicalTape d (actualChild p false i false) × PhysicalTape d (actualChild p false i true))

-- The following arm type retains the exact code space of each child.
abbrev PhysicalArmTape (d : ℕ) (p : WholeHalf) (s : Bool) :=
  (i : Fin (actualArm p s).1) →
    PhysicalTape d (actualChild p s i false) × PhysicalTape d (actualChild p s i true)

instance physicalTapeFinite (d : ℕ) (p : WholeHalf) : Fintype (PhysicalTape d p) := by
  induction d generalizing p with
  | zero => exact inferInstanceAs (Fintype Bool)
  | succ d ih =>
    let _ (q : WholeHalf) : Fintype (PhysicalTape d q) := ih q
    exact inferInstanceAs (Fintype (Bool × PhysicalArmTape d p true × PhysicalArmTape d p false))

def physicalTapeBit (d : ℕ) (p : WholeHalf) : PhysicalTape d p → Bool :=
  match d with
  | 0 => id
  | _+1 => Prod.fst

abbrev PerChildLaws (d : ℕ) (p : WholeHalf) :=
  (s : Bool) → (i : Fin (actualArm p s).1) → (b : Bool) →
    Probe.Law (PhysicalTape d (actualChild p s i b))

def physicalArmTapeLaw (d : ℕ) (p : WholeHalf) (q : PerChildLaws d p) (s : Bool) :
    Probe.Law (PhysicalArmTape d p s) :=
  dependentReports (fun i => joint (q s i false) (fun _ => q s i true))

def childHit (d : ℕ) (p : WholeHalf) (s : Bool) (i : Fin (actualArm p s).1)
    (v : PhysicalTape d (actualChild p s i false) × PhysicalTape d (actualChild p s i true)) : Prop :=
  physicalTapeBit d (actualChild p s i false) v.1 = true ∧
    physicalTapeBit d (actualChild p s i true) v.2 = true

def physicalArmSafe (d : ℕ) (p : WholeHalf) (s : Bool) (t : PhysicalArmTape d p s) : Prop :=
  ∀ i,¬childHit d p s i (t i)

theorem dependent_all_mass {I : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i,Fintype (X i)]
    (μ : ∀ i,Probe.Law (X i)) (safe : ∀ i,X i → Prop) :
    eventMass (dependentReports μ) (fun b => ∀ i,safe i (b i)) =
      ∏ i,eventMass (μ i) (safe i) := by
  unfold eventMass prob
  have he : (keep (fun b : ∀ i, X i => ∀ i,safe i (b i))).bit =
      (fun b => ∏ i,(keep (safe i)).bit (b i)) := by
    funext b
    by_cases h : ∀ i,safe i (b i)
    · simp [keep,h]
    · obtain ⟨j,hj⟩ := not_forall.mp h
      have hz : (∏ i,(keep (safe i)).bit (b i)) = 0 :=
        prod_eq_zero (mem_univ j) (by simp [keep,hj])
      rw [hz]
      exact ite_eq_right (fun h => hj (h j))
  rw [he,dependentReports_avg_prod]

theorem physicalArmTape_mass (d : ℕ) (p : WholeHalf) (q : PerChildLaws d p) (s : Bool)
    (h : ∀ i b,eventMass (q s i b) (fun v => physicalTapeBit d (actualChild p s i b) v = true) =
        (actualChild p s i b 0).val) :
    eventMass (physicalArmTapeLaw d p q s) (physicalArmSafe d p s) =
      (bareArmValue (actualArm p s)).val := by
  have hp : eventMass (physicalArmTapeLaw d p q s) (physicalArmSafe d p s) =
      ∏ i,eventMass (joint (q s i false) (fun _ => q s i true)) (fun v => ¬childHit d p s i v) := by
    unfold physicalArmTapeLaw physicalArmSafe
    exact @dependent_all_mass _ _ (instDecidableEqFin (actualArm p s).1) _ _
      (fun i => joint (q s i false) (fun _ => q s i true))
      (fun i v => ¬childHit d p s i v)
  rw [hp]
  change (∏ i,eventMass (joint (q s i false) (fun _ => q s i true)) (fun v => ¬childHit d p s i v)) =
    ∏ i, (1-((actualArm p s).2 i).1.val*((actualArm p s).2 i).2.val)
  apply prod_congr rfl
  intro i _
  rw [eventMass_complement]
  have hj : eventMass (joint (q s i false) (fun _ => q s i true)) (childHit d p s i) =
      eventMass (q s i false) (fun v => physicalTapeBit d (actualChild p s i false) v = true)*
      eventMass (q s i true) (fun v => physicalTapeBit d (actualChild p s i true) v = true) :=
    eventMass_product (q s i false) (q s i true)
      (fun v => physicalTapeBit d (actualChild p s i false) v = true)
      (fun v => physicalTapeBit d (actualChild p s i true) v = true)
  rw [hj,h i false,h i true]
  simp [actualChild_zero]

def physicalTapeStep (d : ℕ) (p : WholeHalf) (q : PerChildLaws d p) :
    Probe.Law (PhysicalTape (d+1) p) :=
  push (rootSelected (physicalArmTapeLaw d p q true) (physicalArmTapeLaw d p q false)
    (physicalArmSafe d p true) (physicalArmSafe d p false))
    (fun z => (decide (rootHardFalse (physicalArmSafe d p true) (physicalArmSafe d p false) z),z))

theorem physicalTapeStep_bit (d : ℕ) (p : WholeHalf) (q : PerChildLaws d p)
    (hp : windowCoherent p) (hi : halfInterior p)
    (h : ∀ s i b,eventMass (q s i b) (fun v => physicalTapeBit d (actualChild p s i b) v = true) =
        (actualChild p s i b 0).val) :
    push (physicalTapeStep d p q) (physicalTapeBit (d+1) p) =
      booleanProbe (p 0).val (p 0).property := by
  have hL := physicalArmTape_mass d p q true (h true)
  have hR := physicalArmTape_mass d p q false (h false)
  have hfield : (p 0).val = fieldU (bareArmValue (actualArm p true)).val (bareArmValue (actualArm p false)).val :=
    congrArg Subtype.val (hp 0)
  have hW : 0 < fieldW (bareArmValue (actualArm p true)).val (bareArmValue (actualArm p false)).val := by
    have ha := bareArm_pos_of_interior (actualArm p true) (actualArm_interior hi true)
    unfold fieldW
    nlinarith [mul_nonneg (sub_nonneg.mpr (bareArmValue (actualArm p true)).property.2)
        (bareArmValue (actualArm p false)).property.1]
  have he := variableBP_boundary (physicalArmTapeLaw d p q true) (physicalArmTapeLaw d p q false)
    (physicalArmSafe d p true) (physicalArmSafe d p false) (p 0).val (p 0).property
    (by rw [hL,hR]; exact hfield) (by rwa [hL,hR])
  rw [← he]
  apply law_ext
  intro f
  unfold physicalTapeStep
  rw [avg_push,avg_push,avg_push]
  rfl

def physicalTapeLaw : (d : ℕ) → (p : WholeHalf) → Probe.Law (PhysicalTape d p)
  | 0,p => booleanProbe (p 0).val (p 0).property
  | n+1,p => physicalTapeStep n p (fun s i b => physicalTapeLaw n (actualChild p s i b))

theorem physicalTapeLaw_bit_mass (d : ℕ) (p : WholeHalf)
    (hp : windowCoherent p) (hi : halfInterior p) :
    eventMass (physicalTapeLaw d p) (fun v => physicalTapeBit d p v = true) = (p 0).val := by
  induction d generalizing p with
  | zero => exact booleanProbe_true _ _
  | succ d ih =>
    have h := physicalTapeStep_bit d p _ hp hi (fun s i b => ih (actualChild p s i b)
      (wholeChild_coherent (s,i.val,b) hp) (actualChild_interior hi s i b))
    rw [← trueMass_push_iff (physicalTapeLaw (d+1) p) (physicalTapeBit (d+1) p) _ (fun _ => Iff.rfl)]
    change eventMass (push (physicalTapeStep d p _) (physicalTapeBit (d+1) p)) (· = true) = _
    rw [h,booleanProbe_true]

#print axioms actualChild_zero
#print axioms physicalArmTape_mass
#print axioms physicalTapeStep_bit
#print axioms physicalTapeLaw_bit_mass
end Response.SATModel.EnergyBridge