module

public import BookPrivateCavitySameMStaticTrueDegreeGateClosure
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

def degreeGateSetStep (mask : Offer→Bool) (G : Finset Edge) (t : Offer) : Finset Edge :=
  if mask t=true ∧ t.edges.toFinset⊆G then G\t.edges.toFinset else G

def degreeGateSetScan (mask : Offer→Bool) (A : List Offer) (G : Finset Edge) : Finset Edge :=
  A.foldl (degreeGateSetStep mask) G

def degreeGateShare (u t : Offer) : Prop := ∃ e,e∈u.edges ∧ e∈t.edges

/-- Inductive chronological certificate: start at an externally changed
offer, relay across a shared resource at a strictly later offer slot,
or skip a slot. Thus any retained-edge disagreement yields a *backward*
path to a changed offer with strictly decreasing priority. -/
inductive DegreeGateInfluence (bad : Offer→Prop) : List Offer→Offer→Prop
  | start {A t} : bad t → DegreeGateInfluence bad (A++[t]) t
  | relay {A u t} : DegreeGateInfluence bad A u → degreeGateShare u t →
      DegreeGateInfluence bad (A++[t]) t
  | skip {A u t} : DegreeGateInfluence bad A u → DegreeGateInfluence bad (A++[t]) u

theorem degree_gate_scan_append (mask : Offer→Bool) (A : List Offer) (G : Finset Edge) (t : Offer) :
    degreeGateSetScan mask (A++[t]) G=degreeGateSetStep mask (degreeGateSetScan mask A G) t := by
  simp [degreeGateSetScan,List.foldl_append]

theorem degree_gate_step_new_difference (l r : Offer→Bool) (leftG rightG : Finset Edge)
    (t : Offer) (e : Edge) (hOld : e∈leftG ↔ e∈rightG)
    (hNew : ¬(e∈degreeGateSetStep l leftG t ↔ e∈degreeGateSetStep r rightG t)) :
    e∈t.edges ∧ (l t≠r t ∨ ∃ x∈t.edges,¬(x∈leftG↔x∈rightG)) := by
  classical
  have hMem : e∈t.edges := by
    by_contra hNo
    have hNo' : e∉t.edges.toFinset := fun h=>hNo (List.mem_toFinset.mp h)
    apply hNew
    unfold degreeGateSetStep
    split <;> split <;> simp [Finset.mem_sdiff,hNo',hOld]
  refine ⟨hMem,?_⟩
  by_cases hEq : l t=r t
  · right
    by_contra h
    have hs : t.edges.toFinset⊆leftG ↔ t.edges.toFinset⊆rightG := by
      constructor <;> intro hF x hx
      · exact (Classical.not_not.mp (fun hh=>h ⟨x,List.mem_toFinset.mp hx,hh⟩)).mp (hF hx)
      · exact (Classical.not_not.mp (fun hh=>h ⟨x,List.mem_toFinset.mp hx,hh⟩)).mpr (hF hx)
    apply hNew
    unfold degreeGateSetStep
    by_cases hP : r t=true ∧ t.edges.toFinset⊆rightG
    · have hQ : l t=true ∧ t.edges.toFinset⊆leftG := ⟨hEq.trans hP.1,hs.mpr hP.2⟩
      simp only [ite_eq_left hP,ite_eq_left hQ,Finset.mem_sdiff,hOld]
    · have hQ : ¬(l t=true ∧ t.edges.toFinset⊆leftG) := fun hQ=>hP ⟨hEq.symm.trans hQ.1,hs.mp hQ.2⟩
      simp only [ite_eq_right hP,ite_eq_right hQ,hOld]
  · exact Or.inl hEq

theorem degree_gate_scan_difference_has_chronological_witness
    (l r : Offer→Bool) (A : List Offer) (G : Finset Edge) (e : Edge)
    (h : ¬(e∈degreeGateSetScan l A G ↔ e∈degreeGateSetScan r A G)) :
    ∃ t,e∈t.edges ∧ DegreeGateInfluence (fun t=>l t≠r t) A t := by
  induction A using List.reverseRecOn generalizing e with
  | nil =>
    exact False.elim (h (by rfl))
  | append_singleton A t ih =>
    rw [degree_gate_scan_append,degree_gate_scan_append] at h
    by_cases hOld : e∈degreeGateSetScan l A G ↔ e∈degreeGateSetScan r A G
    · obtain ⟨he,hD|⟨u,hu,hU⟩⟩ := degree_gate_step_new_difference l r _ _ t e hOld h
      · exact ⟨t,he,.start hD⟩
      · obtain ⟨j,hju,hj⟩ := ih u hU
        exact ⟨t,he,.relay hj ⟨u,hju,hu⟩⟩
    · obtain ⟨j,hje,hj⟩ := ih e hOld
      exact ⟨j,hje,.skip hj⟩
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
