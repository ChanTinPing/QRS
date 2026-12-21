module

public import SATEnergyFiniteReportCover
public import Response.ER.Iid
@[expose] public section

/-!
# The true hard/soft coverage law at a fixed signed variable

The two arm lists are independent only before the compatibility
condition. Their no-hit probabilities enter as physical products of
per-clause no-hit probabilities; old contradictory hard marks are then
discarded. The three surviving probabilities are exactly U,V,C.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Finset Response.ER Response.ER.Probe Response.ER.Pins Response.SATGraph

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I]

def listedArm (q : I → Probe.Law X) : Probe.Law (I → X) where
  w a := ∏ i, (q i).w (a i)
  nonneg a := prod_nonneg (fun _ _ => (q _).nonneg _)
  total := by
    rw [← Fintype.prod_sum (fun i : I => (q i).w)]
    simp [(q _).total]

theorem eventMass_complement (q : Probe.Law X) (P : X → Prop) :
    eventMass q (fun x => ¬P x) = 1-eventMass q P := by
  have h : (fun x => (keep (fun y => ¬P y)).bit x) = (Pins.flip (keep P)).bit := by
    funext x
    by_cases hx : P x <;> simp [keep,Pins.flip,hx]
  unfold eventMass prob
  have hz := congrArg (avg q) h
  exact hz.trans (opposite q (keep P))

theorem listedArm_no_hit (q : I → Probe.Law X) (NoHit : I → X → Prop) :
    eventMass (listedArm q) (fun a => ∀ i,NoHit i (a i)) =
      ∏ i,eventMass (q i) (NoHit i) := by
  have he (a : I → X) : (keep (fun a => ∀ i,NoHit i (a i))).bit a =
      ∏ i,(keep (NoHit i)).bit (a i) := by
    by_cases h : ∀ i,NoHit i (a i)
    · have hi (i : I) : (keep (NoHit i)).bit (a i) = 1 := by simp [keep,h i]
      rw [show (keep (fun a => ∀ i,NoHit i (a i))).bit a = 1 by simp [keep,h]]
      simp only [hi,prod_const_one]
    · obtain ⟨i,hi⟩ := not_forall.mp h
      have hq : ¬∀ j,NoHit j (a j) := fun hall => hi (hall i)
      rw [show (keep (fun a => ∀ j,NoHit j (a j))).bit a = 0 by simp [keep,hq]]
      symm
      apply Finset.prod_eq_zero (mem_univ i)
      simp [keep,hi]
  unfold eventMass prob avg listedArm
  simp_rw [he,← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]

theorem conditioned_event_of_sub {X : Type} [Fintype X] (q : Probe.Law X) (K P : X → Prop)
    (hK : 0 < eventMass q K) (h : ∀ x,P x → K x) :
    eventMass (after q (keep K)) P = eventMass q P/eventMass q K := by
  have he (x : X) : (keep K).bit x*(keep P).bit x = (keep P).bit x := by
    by_cases hp : P x
    · simp [keep,hp,h x hp]
    · simp [keep,hp]
  apply (eq_div_iff hK.ne').mpr
  rw [mul_comm]
  have hq := bayes q (keep K) (keep P).bit
  change eventMass q K * eventMass (after q (keep K)) P = _
    at hq
  simpa only [he,eventMass,prob] using hq

variable (q : Probe.Law X) (l : Probe.Law Y) (NoOpp : X → Prop) (NoSame : Y → Prop)

def rootCompatible (p : X × Y) := NoOpp p.1 ∨ NoSame p.2
def rootHardFalse (p : X × Y) := ¬NoOpp p.1 ∧ NoSame p.2
def rootHardTrue (p : X × Y) := NoOpp p.1 ∧ ¬NoSame p.2
def rootSoft (p : X × Y) := NoOpp p.1 ∧ NoSame p.2

def rootSelected := after (joint q (fun _ => l)) (keep (rootCompatible NoOpp NoSame))

theorem rootCompatible_mass :
    eventMass (joint q (fun _ => l)) (rootCompatible NoOpp NoSame) =
      fieldW (eventMass q NoOpp) (eventMass l NoSame) := by
  have he : rootCompatible NoOpp NoSame = (fun p => ¬(¬NoOpp p.1 ∧ ¬NoSame p.2)) := by
    funext p
    by_cases h : NoOpp p.1 <;> simp [rootCompatible,h]
  rw [he,eventMass_complement,eventMass_product q l (fun x => ¬NoOpp x) (fun y => ¬NoSame y),
    eventMass_complement,eventMass_complement]
  unfold fieldW
  ring

theorem rootSelected_hardSoft
    (h : 0 < fieldW (eventMass q NoOpp) (eventMass l NoSame)) :
    eventMass (rootSelected q l NoOpp NoSame) (rootHardFalse NoOpp NoSame) =
      fieldU (eventMass q NoOpp) (eventMass l NoSame) ∧
    eventMass (rootSelected q l NoOpp NoSame) (rootHardTrue NoOpp NoSame) =
      fieldV (eventMass q NoOpp) (eventMass l NoSame) ∧
    eventMass (rootSelected q l NoOpp NoSame) (rootSoft NoOpp NoSame) =
      fieldC (eventMass q NoOpp) (eventMass l NoSame) := by
  have hp : 0 < eventMass (joint q (fun _ => l)) (rootCompatible NoOpp NoSame) := by
    rw [rootCompatible_mass]; exact h
  refine ⟨?_,?_,?_⟩ <;> unfold rootSelected <;>
    rw [conditioned_event_of_sub _ _ _ hp,rootCompatible_mass]
  · unfold rootHardFalse fieldU
    rw [eventMass_product q l (fun x => ¬NoOpp x) NoSame,eventMass_complement]
  · exact fun p hp => Or.inr hp.2
  · unfold rootHardTrue fieldV
    rw [eventMass_product q l NoOpp (fun y => ¬NoSame y),eventMass_complement]
    ring
  · exact fun p hp => Or.inl hp.1
  · unfold rootSoft fieldC
    rw [eventMass_product]
  · exact fun p hp => Or.inl hp.1

#print axioms listedArm_no_hit
#print axioms rootCompatible_mass
#print axioms rootSelected_hardSoft
end Response.SATModel.EnergyBridge
