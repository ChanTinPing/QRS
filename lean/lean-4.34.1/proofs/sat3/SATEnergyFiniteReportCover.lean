module

public import SATEnergySameFullSelection
@[expose] public section

/-!
# Finite physical report cover and the true proposal charge

The union bound is on one actual full selected report. A proposed false
literal is sampled once and independently of the marks defining initial
legality. Conditioning on those marks therefore leaves its probability
unchanged. Multiple marked requests are allowed and simply all charged.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Finset Response.ER Response.ER.Probe Response.ER.Pins Response.SATGraph

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]

theorem eventMass_imp (q : Probe.Law X) (P Q : X → Prop) (h : ∀ x,P x → Q x) :
    eventMass q P ≤ eventMass q Q := by
  apply Probe.mono
  intro x
  by_cases hp : P x
  · simp [keep,hp,h x hp]
  · rw [show (keep P).bit x = 0 by simp [keep,hp]]
    exact (keep Q).nn x

theorem eventMass_cover (q : Probe.Law X) (Request Own : X → Prop) (Mark : I → X → Prop)
    (h : ∀ x, Request x → Own x ∨ ∃ i, Mark i x) :
    eventMass q Request ≤ eventMass q Own + ∑ i,eventMass q (Mark i) := by
  unfold eventMass prob
  rw [← SATGraph.avg_sum,← Probe.add]
  apply Probe.mono
  intro x
  have hm (i : I) : 0 ≤ (keep (Mark i)).bit x := (keep _).nn _
  by_cases hr : Request x
  · rw [show (keep Request).bit x=1 by simp [keep,hr]]
    rcases h x hr with ho|⟨i,hi⟩
    · rw [show (keep Own).bit x=1 by simp [keep,ho]]
      exact le_add_of_nonneg_right (sum_nonneg (fun i _ => hm i))
    · have hh : (1:ℝ) ≤ ∑ j,(keep (Mark j)).bit x := by
        have hh := single_le_sum (s := univ)
          (f := fun j => (keep (Mark j)).bit x) (fun j _ => hm j) (mem_univ i)
        simpa only [keep,hi,ite_true] using hh
      exact hh.trans (le_add_of_nonneg_left ((keep Own).nn _))
  · rw [show (keep Request).bit x=0 by simp [keep,hr]]
    exact add_nonneg ((keep Own).nn _) (sum_nonneg (fun i _ => hm i))

theorem eventMass_product (q : Probe.Law X) (l : Probe.Law Y) (P : X → Prop) (D : Y → Prop) :
    eventMass (joint q (fun _ => l)) (fun p => P p.1 ∧ D p.2) = eventMass q P*eventMass l D := by
  have he (p : X × Y) : (keep (fun z => P z.1 ∧ D z.2)).bit p = (keep P).bit p.1*(keep D).bit p.2 := by
    by_cases h : P p.1 <;> by_cases hh : D p.2 <;> simp [keep,h,hh]
  unfold eventMass prob
  rw [avg_joint]
  calc
    _ = avg q (fun x => avg l (fun y => (keep P).bit x*(keep D).bit y)) := by
      simp_rw [he]
    _ = _ := by simp_rw [Probe.scale,Probe.scale_right]

theorem proposal_on_actual_selected_marks (q : Probe.Law X) (l : Probe.Law Y)
    (Legal Soft : X → Prop) (Propose : Y → Prop) {δ : ℝ}
    (hd : eventMass l Propose = δ/2) :
    let Q := after (joint q (fun _ => l)) (keep (fun p => Legal p.1))
    eventMass Q (fun p => Soft p.1 ∧ Propose p.2) =
      (δ/2)*eventMass (after q (keep Legal)) Soft := by
  dsimp only
  rw [joint_after,eventMass_product,hd,mul_comm]

theorem eventMass_through_actual_read (q : Probe.Law X) (r : X → Y)
    (P : X → Prop) (Q : Y → Prop) (h : ∀ x, P x → Q (r x)) :
    eventMass q P ≤ eventMass (push q r) Q := by
  apply (eventMass_imp q P (Q ∘ r) h).trans_eq
  unfold eventMass prob
  rw [avg_push]
  rfl

#print axioms eventMass_cover
#print axioms proposal_on_actual_selected_marks
#print axioms eventMass_through_actual_read
end Response.SATModel.EnergyBridge
