module

public import TrueFourCycleLongInjectiveTrunkOldLabels
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem longInjective_true_offer_vertex_bound (n : ℕ) (G : Graph) (t : Offer)
    (ht : t∈liveProposals (physicalCompleteOffers n) G)
    (u : ℕ) (hu : u∈faceVerts t) : u<n :=
  Finset.mem_range.mp (mem_physicalCompleteOffers.mp ((mem_filter.mp ht).1) hu)

theorem longInjective_true_offer_edge_live (n : ℕ) (G : Graph) (t : Offer)
    (ht : t∈liveProposals (physicalCompleteOffers n) G)
    (e : Edge) (he : e∈t.edges) : e∈G := by
  obtain ⟨h₁,h₂,h₃⟩ := (mem_filter.mp ht).2
  simp only [Offer.edges,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl
  exacts [h₁,h₂,h₃]

/-- Reverse readout gives the true link walk and true site eligibility
at every step, not only an abstract label list. The anchor is fixed. -/
theorem longInjective_actual_arm_to_link_path
    (n : ℕ) (G : Graph) (u x : ℕ) (xs : List ℕ) (W : DegreeGateWord)
    (parent : Option Offer)
    (hx : x<n ∧ x≠u ∧ edge u x∈G)
    (hSafe : ∀ y∈xs,y≠u)
    (hN : (x::xs).Nodup)
    (hR : longInjectiveArmRead u x xs W)
    (hW : degreeGateAllowedWord (liveProposals (physicalCompleteOffers n) G)
      (edge u x) parent W) :
    longInjectiveLinkWalk G x xs ∧ ∀ y∈x::xs,y<n ∧ y≠u ∧ edge u y∈G := by
  induction xs generalizing x W parent with
  | nil =>
    exact ⟨trivial,fun y hy=>by simpa [show y=x from by simpa using hy] using hx⟩
  | cons y ys ih =>
    cases W with
    | nil => exact False.elim hR
    | cons z W =>
      obtain ⟨t,e⟩ := z
      obtain ⟨ht,_,_,_,_,hTail⟩ := hW
      obtain ⟨hFace,hEq,hRead⟩ := hR
      subst e
      obtain ⟨hNotX,hTailN⟩ := List.nodup_cons.mp hN
      have hyU := hSafe y (by simp)
      have hxy : x≠y := fun h=>hNotX (by simp [h])
      have hE := JSP960.BookSingleSurvival.AllPairPool.face_edges_three t u x y
        hx.2.1.symm hyU hxy.symm hFace
      have hL : edge x y∈t.edges := by
        have H : edge x y∈faceEdges t := by rw [hE];simp
        simpa only [faceEdges,List.mem_toFinset] using H
      have hR : edge u y∈t.edges := by
        have H : edge u y∈faceEdges t := by rw [hE];simp
        simpa only [faceEdges,List.mem_toFinset] using H
      have hy : y<n ∧ y≠u ∧ edge u y∈G :=
        ⟨longInjective_true_offer_vertex_bound n G t ht y (by rw [hFace];simp),
          hyU,longInjective_true_offer_edge_live n G t ht _ hR⟩
      obtain ⟨hPath,hSites⟩ := ih y W (some t) hy (fun v hv=>hSafe v
        (List.mem_cons_of_mem y hv)) hTailN hRead hTail
      exact ⟨⟨longInjective_true_offer_edge_live n G t ht _ hL,hPath⟩,
        fun v hv=> (List.mem_cons.mp hv).elim (fun r=>r.symm ▸ hx) (hSites v)⟩

theorem longInjective_true_child_started
    (n : ℕ) (G : Graph) (f : Edge) (t : Offer) (u x : ℕ) (old : Finset ℕ) (as : List ℕ)
    (ht : t∈liveProposals (physicalCompleteOffers n) G)
    (hxC : edge u x∈degreeGateFirstChildren f t)
    (hOld : faceVerts t⊆old) (hSafe : ∀ y∈as,y∉old) :
    (x<n ∧ x≠u ∧ edge u x∈G) ∧
      longInjectiveArmParent u x as (some t) ∧ longInjectiveParentOld u x old (some t) := by
  have hX := List.mem_toFinset.mp (mem_erase.mp hxC).2
  have hxu : x≠u := by
    intro H
    subst x
    have HH := longInjective_child_sorted t _ hX
    simp [edge] at HH
  have hFV := off_faceVerts_eq_endpoints_third t (edge u x) hX
  let z := degreeGateThird (edge u x) t
  have hF : faceVerts t={u,x,z} := by
    unfold z
    rw [hFV]
    rcases le_total u x with h|h
    · rw [edge_of_le h]
    · rw [edge_comm u x,edge_of_le h]
      ext v
      simp [or_comm,or_left_comm,or_assoc]
  have hZ0 : z≠u ∧ z≠x := by
    have H := degree_gate_third_desc (edge u x) t hX
    rcases le_total u x with h|h
    · unfold z
      rw [edge_of_le h] at H ⊢
      exact ⟨H.1,H.2.1⟩
    · unfold z
      rw [edge_comm u x,edge_of_le h] at H ⊢
      exact ⟨H.2.1,H.1⟩
  have hZm : z∈old := hOld (by rw [hF];simp)
  refine ⟨⟨longInjective_true_offer_vertex_bound n G t ht x (by rw [hF];simp),hxu,
    longInjective_true_offer_edge_live n G t ht _ hX⟩,?_ ,?_⟩
  · intro t' h
    have hEq := Option.some.inj h
    subst t'
    refine ⟨z,hZ0.1,?_ ,hF⟩
    intro hz
    rcases List.mem_cons.mp hz with H|H
    · exact hZ0.2 H
    · exact hSafe _ H hZm
  · intro t' h
    have hEq := Option.some.inj h
    subst t'
    exact ⟨z,hZm,hF⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
