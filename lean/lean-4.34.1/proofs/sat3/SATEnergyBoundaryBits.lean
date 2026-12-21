module

public import SATEnergyPhysicalHardLaw
@[expose] public section

/-!
# Check the compatible boundary-bit law from actual SAT star fields

A finite probability law on a Boolean report is determined by its mass
on true. At a clause cavity true means both branches send a false
warning. At a variable cavity true means the variable is forced to
falsify its parent literal after the real compatibility filter.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Finset Response.ER Response.ER.Probe Response.ER.Pins Response.SATGraph

def booleanProbe (u : ℝ) (hu : u ∈ Set.Icc 0 1) : Probe.Law Bool where
  w b := if b then u else 1-u
  nonneg b := by cases b; exact sub_nonneg.mpr hu.2; exact hu.1
  total := by rw [Fintype.sum_bool]; simp

theorem booleanProbe_true (u : ℝ) (hu : u ∈ Set.Icc 0 1) :
    eventMass (booleanProbe u hu) (· = true) = u := by
  simp [eventMass,prob,avg,keep,booleanProbe]

theorem boolLaw_determined (p q : Probe.Law Bool)
    (h : eventMass p (· = true) = eventMass q (· = true)) : p = q := by
  have hT : p.w true = q.w true := by simpa [eventMass,prob,avg,keep,Fintype.sum_bool] using h
  apply law_weights
  intro b
  cases b with
  | false =>
    have hp := p.total
    have hq := q.total
    rw [Fintype.sum_bool] at hp hq
    linarith
  | true => exact hT

theorem trueMass_push_iff {X : Type} [Fintype X] (p : Probe.Law X) (f : X → Bool) (P : X → Prop)
    (h : ∀ x,f x = true ↔ P x) :
    eventMass (push p f) (· = true) = eventMass p P := by
  unfold eventMass prob
  rw [avg_push]
  apply congrArg (avg p)
  funext x
  simp [keep,h x]

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem clauseBP_boundary (p : Probe.Law X) (q : Probe.Law Y) (f : X → Bool) (g : Y → Bool)
    (u : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h : u = eventMass p (fun x => f x = true)*eventMass q (fun y => g y = true)) :
    push (joint p (fun _ => q)) (fun z => f z.1 && g z.2) = booleanProbe u hu := by
  apply boolLaw_determined
  rw [trueMass_push_iff _ _ (fun z => f z.1 = true ∧ g z.2 = true) (fun z => by simp),
    eventMass_product p q (fun x => f x = true) (fun y => g y = true),booleanProbe_true,← h]

theorem variableBP_boundary (p : Probe.Law X) (q : Probe.Law Y) (safeL : X → Prop) (safeR : Y → Prop)
    (u : ℝ) (hu : u ∈ Set.Icc 0 1)
    (hf : u = fieldU (eventMass p safeL) (eventMass q safeR))
    (hW : 0 < fieldW (eventMass p safeL) (eventMass q safeR)) :
    push (rootSelected p q safeL safeR) (fun z => decide (rootHardFalse safeL safeR z)) =
      booleanProbe u hu := by
  apply boolLaw_determined
  rw [trueMass_push_iff _ _ (rootHardFalse safeL safeR) (fun _ => by simp),
    (rootSelected_hardSoft p q safeL safeR hW).1,booleanProbe_true,← hf]

#print axioms boolLaw_determined
#print axioms clauseBP_boundary
#print axioms variableBP_boundary
end Response.SATModel.EnergyBridge
