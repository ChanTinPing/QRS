module

public import TrueFourCycleThinCleanTrunkRoster
public import TrueFourCycleIndependentOffShortBackwardFaceFootprint
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Anchor and ordered starts over two nonparent child edges. -/
def offThinPositivePortRoster (u v w : ℕ) : Finset (ℕ×ℕ×ℕ) :=
  {(u,w,w),(v,w,w),(w,u,u),(w,u,v),(w,v,u),(w,v,v)}

theorem off_thin_positive_port_roster_mem (u v w x s t : ℕ)
    (huv : u≠v) (huw : u≠w) (hvw : v≠w) :
    (x,s,t)∈offThinPositivePortRoster u v w ↔
      edge x s∈({edge u w,edge v w}:Finset Edge) ∧
      edge x t∈({edge u w,edge v w}:Finset Edge) := by
  simp only [offThinPositivePortRoster,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
    edge_eq_iff]
  constructor
  · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> simp
  · intro h
    rcases h with ⟨((⟨h₁,h₂⟩|⟨h₁,h₂⟩)|(⟨h₁,h₂⟩|⟨h₁,h₂⟩)),
      ((⟨h₃,h₄⟩|⟨h₃,h₄⟩)|(⟨h₃,h₄⟩|⟨h₃,h₄⟩))⟩ <;> subst x s t <;> simp_all

theorem off_thin_positive_port_roster_card (u v w : ℕ)
    (huv : u≠v) (huw : u≠w) (hvw : v≠w) :
    (offThinPositivePortRoster u v w).card=6 := by
  have h₁ : (u,w,w)∉({(v,w,w),(w,u,u),(w,u,v),(w,v,u),(w,v,v)}:Finset (ℕ×ℕ×ℕ)) := by
    simp [huv,huw]
  have h₂ : (v,w,w)∉({(w,u,u),(w,u,v),(w,v,u),(w,v,v)}:Finset (ℕ×ℕ×ℕ)) := by
    simp [hvw]
  have h₃ : (w,u,u)∉({(w,u,v),(w,v,u),(w,v,v)}:Finset (ℕ×ℕ×ℕ)) := by
    simp [huv]
  have h₄ : (w,u,v)∉({(w,v,u),(w,v,v)}:Finset (ℕ×ℕ×ℕ)) := by
    simp [huv]
  have h₅ : (w,v,u)∉({(w,v,v)}:Finset (ℕ×ℕ×ℕ)) := by simp [huv]
  unfold offThinPositivePortRoster
  rw [Finset.card_insert_of_not_mem h₁,Finset.card_insert_of_not_mem h₂,
    Finset.card_insert_of_not_mem h₃,Finset.card_insert_of_not_mem h₄,
    Finset.card_insert_of_not_mem h₅,Finset.card_singleton]

/-- The child choices are the literal edges of the actual live σ.
The common offer contributes exactly six anchor and ordered-exit
choices, irrespective of its position in the prefix. -/
theorem off_thin_actual_positive_port_card (σ : Offer) (e : Edge) (he : e∈σ.edges) :
    let w := degreeGateThird e σ
    let P := offThinPositivePortRoster e.1 e.2 w
    P.card=6 ∧ ∀ x s t,(x,s,t)∈P ↔
      edge x s∈σ.edges.toFinset.erase e ∧ edge x t∈σ.edges.toFinset.erase e := by
  intro w P
  have hA := σ.ab.ne
  have hB := σ.bc.ne
  have hC := (σ.ab.trans σ.bc).ne
  have hF : faceVerts σ={e.1,e.2,w} := off_faceVerts_eq_endpoints_third σ e he
  have h₁ : e.1≠e.2 := by
    simp only [Offer.edges,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl <;> assumption
  have h₂ : e.1≠w := by
    intro eq
    have H := congrArg Finset.card hF
    have hv : ({e.1,e.2,w}:Finset ℕ)={e.1,e.2} := by
      ext n
      simp [←eq,or_comm]
    rw [faceVerts_card,hv,Finset.card_insert_of_not_mem (by simpa using h₁),Finset.card_singleton] at H
    omega
  have h₃ : e.2≠w := by
    intro eq
    have H := congrArg Finset.card hF
    have hv : ({e.1,e.2,w}:Finset ℕ)={e.1,e.2} := by
      simp [←eq]
    rw [faceVerts_card,hv,Finset.card_insert_of_not_mem (by simpa using h₁),Finset.card_singleton] at H
    omega
  have heSort : e.1≤e.2 := by
    simp only [Offer.edges,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl <;> first
    | exact σ.ab.le
    | exact σ.bc.le
    | exact (σ.ab.trans σ.bc).le
  have hE : edge e.1 e.2=e := by rw [edge_of_le heSort]
  have hEx : ∀ x y, edge x y∈σ.edges.toFinset.erase e ↔
      edge x y∈({edge e.1 w,edge e.2 w}:Finset Edge) := by
    intro x y
    have hP : edge x y=e ↔ (x=e.1 ∧ y=e.2) ∨ (x=e.2 ∧ y=e.1) :=
      (show edge x y=e ↔ edge x y=edge e.1 e.2 by rw [hE]).trans edge_eq_iff
    rw [Finset.mem_erase, List.mem_toFinset, ←mem_faceEdges, edge_mem_faceEdges_iff, hF]
    simp only [ne_eq, hP, Finset.mem_insert, Finset.mem_singleton, edge_eq_iff]
    omega
  refine ⟨off_thin_positive_port_roster_card _ _ _ h₁ h₂ h₃,fun x s t=>?_⟩
  rw [off_thin_positive_port_roster_mem _ _ _ _ _ _ h₁ h₂ h₃,hEx,hEx]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
