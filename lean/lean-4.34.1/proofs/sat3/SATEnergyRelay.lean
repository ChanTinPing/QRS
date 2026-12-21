module

public import SATEnergyBridge
public import Response.SATGraph.Selection
@[expose] public section

/-!
# Exact physical selected relay of an extra child clause

Build the actual product of three bare branch records and condition only
on compatibility of the added hit with the old hard value. A relay input
that is soft cannot itself produce the forbidden all-hard-false child
pair. This makes the physical conditional relay atom exactly the product
of the three bare masses divided by its normalizer. It instantiates the
local measure in North II (2); it is not a global claim about graph laws.
-/
noncomputable section
open scoped Classical
namespace Response.SATModel.EnergyBridge
open Finset Response.ER Response.ER.Pins Response.SATGraph

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

def eventMass {A : Type} [Fintype A] (μ : Probe.Law A) (P : A → Prop) : ℝ :=
  Pins.prob μ (keep P)

def relayProduct (μ : Probe.Law X) (ν : Probe.Law Y) (ξ : Probe.Law Z) :
    Probe.Law (X × Y × Z) :=
  joint μ (fun _ => joint ν (fun _ => ξ))

def tripleEvent (A : X → Prop) (B : Y → Prop) (C : Z → Prop) :
    X × Y × Z → Prop :=
  fun p => A p.1 ∧ B p.2.1 ∧ C p.2.2

theorem eventMass_triple (μ : Probe.Law X) (ν : Probe.Law Y) (ξ : Probe.Law Z)
    (A : X → Prop) (B : Y → Prop) (C : Z → Prop) :
    eventMass (relayProduct μ ν ξ) (tripleEvent A B C) =
      eventMass μ A * eventMass ν B * eventMass ξ C := by
  unfold eventMass Pins.prob relayProduct
  simp_rw [avg_joint]
  have h (x : X) (y : Y) (z : Z) :
      (keep (tripleEvent A B C)).bit (x,y,z) =
        (keep A).bit x * ((keep B).bit y * (keep C).bit z) := by
    by_cases hA : A x <;> by_cases hB : B y <;> by_cases hC : C z <;>
      simp [keep,tripleEvent,hA,hB,hC]
  simp_rw [h, Probe.scale, Probe.scale_right]
  ring

def relayNormalizer (μ : Probe.Law X) (ν : Probe.Law Y) (ξ : Probe.Law Z)
    (oldTrue : X → Prop) (leftFalse : Y → Prop) (rightFalse : Z → Prop) : ℝ :=
  1 - eventMass μ oldTrue * eventMass ν leftFalse * eventMass ξ rightFalse

def relayCompatibility (oldTrue : X → Prop) (leftFalse : Y → Prop) (rightFalse : Z → Prop) :
    X × Y × Z → Prop :=
  fun p => ¬ tripleEvent oldTrue leftFalse rightFalse p

theorem relayCompatibility_mass (μ : Probe.Law X) (ν : Probe.Law Y) (ξ : Probe.Law Z)
    (oldTrue : X → Prop) (leftFalse : Y → Prop) (rightFalse : Z → Prop) :
    eventMass (relayProduct μ ν ξ) (relayCompatibility oldTrue leftFalse rightFalse) =
      relayNormalizer μ ν ξ oldTrue leftFalse rightFalse := by
  unfold eventMass Pins.prob
  have he (p : X × Y × Z) :
      (keep (relayCompatibility oldTrue leftFalse rightFalse)).bit p =
        (Pins.flip (keep (tripleEvent oldTrue leftFalse rightFalse))).bit p := by
    by_cases hp : tripleEvent oldTrue leftFalse rightFalse p <;>
      simp [keep,Pins.flip,relayCompatibility,hp]
  rw [show (keep (relayCompatibility oldTrue leftFalse rightFalse)).bit = _ from funext he]
  change Pins.prob (relayProduct μ ν ξ) (Pins.flip (keep (tripleEvent oldTrue leftFalse rightFalse))) = _
  rw [Pins.opposite, ← eventMass, eventMass_triple]
  rfl

def selectedRelay (μ : Probe.Law X) (ν : Probe.Law Y) (ξ : Probe.Law Z)
    (oldTrue : X → Prop) (leftFalse : Y → Prop) (rightFalse : Z → Prop) :
    Probe.Law (X × Y × Z) :=
  Pins.after (relayProduct μ ν ξ) (keep (relayCompatibility oldTrue leftFalse rightFalse))

/-- This is an equality of physical selected measures, rather than a
bound for unspecified random variables. A later repair calculation may
pay less than this mass if it demands additional past conditions. -/
theorem selectedRelay_atom (μ : Probe.Law X) (ν : Probe.Law Y) (ξ : Probe.Law Z)
    (oldTrue : X → Prop) (leftFalse : Y → Prop) (rightFalse : Z → Prop)
    (ready : X → Prop) (sends : Y → Prop) (oldFalse : Z → Prop)
    (hsoft : ∀ y, sends y → ¬ leftFalse y)
    (hp : 0 < relayNormalizer μ ν ξ oldTrue leftFalse rightFalse) :
    eventMass (selectedRelay μ ν ξ oldTrue leftFalse rightFalse)
        (tripleEvent ready sends oldFalse) =
      eventMass μ ready * eventMass ν sends * eventMass ξ oldFalse /
        relayNormalizer μ ν ξ oldTrue leftFalse rightFalse := by
  have h := Pins.bayes (relayProduct μ ν ξ) (keep (relayCompatibility oldTrue leftFalse rightFalse))
    ((keep (tripleEvent ready sends oldFalse)).bit)
  change eventMass (relayProduct μ ν ξ) (relayCompatibility oldTrue leftFalse rightFalse) *
      eventMass (selectedRelay μ ν ξ oldTrue leftFalse rightFalse)
        (tripleEvent ready sends oldFalse) = _ at h
  rw [relayCompatibility_mass] at h
  have he (p : X × Y × Z) : (keep (relayCompatibility oldTrue leftFalse rightFalse)).bit p *
    (keep (tripleEvent ready sends oldFalse)).bit p =
      (keep (tripleEvent ready sends oldFalse)).bit p := by
    by_cases hp' : tripleEvent ready sends oldFalse p
    · have hl : relayCompatibility oldTrue leftFalse rightFalse p := by
        intro hBad
        exact hsoft p.2.1 hp'.2.1 hBad.2.1
      simp [keep,hp',hl]
    · simp [keep,hp']
  simp_rw [he] at h
  rw [← Pins.prob, ← eventMass, eventMass_triple] at h
  rw [eq_div_iff hp.ne',mul_comm]
  exact h

def fieldW (A D : ℝ) : ℝ := A + D - A*D
def fieldU (A D : ℝ) : ℝ := (1-A)*D/fieldW A D
def fieldV (A D : ℝ) : ℝ := (1-D)*A/fieldW A D
def fieldC (A D : ℝ) : ℝ := A*D/fieldW A D

theorem fieldW_insert (A D w : ℝ) (hW : fieldW A D ≠ 0) :
    fieldW (A*(1-w)) D = fieldW A D * (1-w*fieldV A D) := by
  unfold fieldV
  field_simp
  unfold fieldW
  ring

theorem fieldU_insert (A D w : ℝ) (hW : fieldW A D ≠ 0)
    (hz : 1-w*fieldV A D ≠ 0) :
    fieldU (A*(1-w)) D =
      (fieldU A D + w*fieldC A D)/(1-w*fieldV A D) := by
  unfold fieldU fieldC
  rw [fieldW_insert A D w hW]
  field_simp
  ring

/-- The original two-clause kernel denominator, expanded in the natural
three nonnegative root masses with no exchange-of-sign convention needed. -/
theorem fieldKernel_identity (A D w p : ℝ) (hW : fieldW A D ≠ 0) :
    1-(1-A+A*w)*(1-D+D*p) =
      fieldW A D * (1-w*fieldV A D-p*fieldU A D-w*p*fieldC A D) := by
  unfold fieldV fieldU fieldC
  field_simp
  unfold fieldW
  ring

#print axioms eventMass_triple
#print axioms relayCompatibility_mass
#print axioms selectedRelay_atom
#print axioms fieldW_insert
#print axioms fieldU_insert
#print axioms fieldKernel_identity
end Response.SATModel.EnergyBridge
