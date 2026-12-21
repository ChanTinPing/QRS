module

public import BookPrivateCavitySameMStaticTrueDegreeGateWordRank
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

def degreeGateDisableRoot (mask : Offer→Bool) (e : Edge) (t : Offer) : Bool :=
  mask t && decide (e∉t.edges)

def degreeGateAvoidRoot (mask : Offer→Bool) (e : Edge) (G : Finset Edge) : List Offer→Prop
  | [] => True
  | t::A => ¬(mask t=true ∧ t.edges.toFinset⊆G ∧ e∈t.edges) ∧
    degreeGateAvoidRoot mask e (degreeGateSetStep (degreeGateDisableRoot mask e) G t) A

private theorem degree_gate_disabled_root_step_eq (mask : Offer→Bool) (G : Finset Edge)
    (e : Edge) (t : Offer) (h : ¬(mask t=true ∧ t.edges.toFinset⊆G ∧ e∈t.edges)) :
    degreeGateSetStep (degreeGateDisableRoot mask e) G t=degreeGateSetStep mask G t := by
  by_cases he : e∈t.edges
  · have hv : ¬(mask t=true ∧ t.edges.toFinset⊆G) :=
      (fun hk=>h ⟨hk.1,hk.2,he⟩)
    simp [degreeGateSetStep,degreeGateDisableRoot,he,hv]
  · simp [degreeGateSetStep,degreeGateDisableRoot,he]

/-- Away from the first genuine root strike, deleting all root offers
from the schedule leaves every graph state unchanged. The exact
survival event is the conjunction of potential misses under this
single root-disabled counterfactual trajectory. -/
theorem degree_gate_root_survival_iff_strike_free (mask : Offer→Bool) (e : Edge)
    (G : Finset Edge) (hE : e∈G) (A : List Offer) :
    e∈degreeGateSetScan mask A G ↔ degreeGateAvoidRoot mask e G A := by
  induction A generalizing G with
  | nil => simpa [degreeGateSetScan,degreeGateAvoidRoot] using hE
  | cons t A ih =>
    change e∈degreeGateSetScan mask A (degreeGateSetStep mask G t) ↔
      ¬(mask t=true ∧ t.edges.toFinset⊆G ∧ e∈t.edges) ∧
        degreeGateAvoidRoot mask e (degreeGateSetStep (degreeGateDisableRoot mask e) G t) A
    by_cases H : mask t=true ∧ t.edges.toFinset⊆G ∧ e∈t.edges
    · simp only [H,true_and,and_true,not_true_eq_false,false_and,iff_false]
      intro h
      have hAt := degree_gate_setscan_subset _ _ _ h
      rw [degreeGateSetStep,if_pos ⟨H.1,H.2.1⟩] at hAt
      exact (mem_sdiff.mp hAt).2 (List.mem_toFinset.mpr H.2.2)
    · rw [degree_gate_disabled_root_step_eq mask G e t H]
      have hStay : e∈degreeGateSetStep mask G t := by
        unfold degreeGateSetStep
        split_ifs with hp
        · exact mem_sdiff.mpr ⟨hE,fun hLost=>H ⟨hp.1,hp.2,List.mem_toFinset.mp hLost⟩⟩
        · exact hE
      simpa only [H,not_false_eq_true,true_and] using ih _ hStay

theorem degree_gate_avoid_root_prefix (mask : Offer→Bool) (e : Edge) (G : Finset Edge)
    (A : List Offer) :
    degreeGateAvoidRoot mask e G A ↔
      ∀ k : ℕ,∀ t : Offer,A[k]?=some t →
        ¬(mask t=true ∧ t.edges.toFinset⊆degreeGateSetScan (degreeGateDisableRoot mask e) (A.take k) G ∧
          e∈t.edges) := by
  induction A generalizing G with
  | nil => simp [degreeGateAvoidRoot]
  | cons t A ih =>
    simp only [degreeGateAvoidRoot,ih]
    constructor
    · intro H k q hq
      cases k with
      | zero =>
        have hEq : t=q := by simpa using hq
        subst q
        exact H.1
      | succ k =>
        exact H.2 k q hq
    · intro H
      exact ⟨H 0 t rfl,fun k q hq=>H (k+1) q hq⟩
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
