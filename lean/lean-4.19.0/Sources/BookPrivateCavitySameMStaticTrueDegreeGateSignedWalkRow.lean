module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedWalkGeometry
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped BigOperators Classical
noncomputable section

def degreeGateAdjRoster (A : Finset Offer) (e : Edge) : Finset Edge :=
  (A.filter fun t => e ∈ t.edges).biUnion (fun t => t.edges.toFinset.erase e)

theorem degree_gate_mem_adj_roster (A : Finset Offer) (e f : Edge) :
    f∈degreeGateAdjRoster A e ↔ degreeGateAdjWitness A e f := by
  constructor
  · rintro h
    obtain ⟨t,ht,hf⟩ := mem_biUnion.mp h
    obtain ⟨hne,hf'⟩ := mem_erase.mp hf
    exact ⟨Ne.symm hne,t,(mem_filter.mp ht).1,(mem_filter.mp ht).2,List.mem_toFinset.mp hf'⟩
  · rintro ⟨hne,t,ht,he,hf⟩
    exact mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨ht,he⟩,mem_erase.mpr ⟨Ne.symm hne,List.mem_toFinset.mpr hf⟩⟩

theorem degree_gate_adj_roster_card (A : Finset Offer) (e : Edge) :
    (degreeGateAdjRoster A e).card = 2*(A.filter fun t => e∈t.edges).card := by
  let B := A.filter fun t => e ∈ t.edges
  have hD : (↑B : Set Offer).PairwiseDisjoint (fun t : Offer => t.edges.toFinset.erase e) := by
    intro t ht u hu hne
    apply disjoint_left.mpr
    intro f hF hG
    obtain ⟨hne',hf⟩ := mem_erase.mp hF
    exact hne (offer_eq_of_two_edges (Ne.symm hne') (mem_filter.mp ht).2 (List.mem_toFinset.mp hf)
      (mem_filter.mp hu).2 (List.mem_toFinset.mp (mem_of_mem_erase hG)))
  change (B.biUnion (fun t => t.edges.toFinset.erase e)).card = _
  rw [card_biUnion hD]
  calc
    _ = ∑ _t∈B,(2:ℕ) := by
      apply sum_congr rfl
      intro t ht
      rw [card_erase_of_mem (List.mem_toFinset.mpr (mem_filter.mp ht).2),degree_gate_offer_card]
    _ = _ := by simp [B,Nat.mul_comm]

theorem degree_gate_adj_roster_subset (G : Graph) (A : Finset Offer) (hA : ∀ t∈A,Eligible G t) (e : Edge) :
    degreeGateAdjRoster A e⊆G.toFinset := by
  intro f hf
  obtain ⟨_,t,ht,_,hF⟩ := (degree_gate_mem_adj_roster A e f).mp hf
  exact List.mem_toFinset.mpr (eligible_iff_edges.mp (hA t ht) _ hF)

def degreeGateWalk2 (R : Finset Edge) (A : Finset Offer) (e f : Edge) : ℝ :=
  ∑ g∈R, degreeGateTriangleAdj A e g*degreeGateTriangleAdj A g f

theorem degree_gate_walk2_exact_card (R : Finset Edge) (A : Finset Offer) (e f : Edge) :
    degreeGateWalk2 R A e f = ((R.filter fun g => degreeGateAdjWitness A e g ∧ degreeGateAdjWitness A f g).card:ℝ) := by
  classical
  unfold degreeGateWalk2
  have hS (g : Edge) :
    degreeGateTriangleAdj A e g * degreeGateTriangleAdj A g f =
      if degreeGateAdjWitness A e g ∧ degreeGateAdjWitness A f g then (1:ℝ) else 0 := by
    rw [degree_gate_adj_is_indicator,degree_gate_adj_is_indicator,
      degree_gate_adj_witness_symm A g f]
    split_ifs <;> simp_all
  simp only [hS,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem degree_gate_walk2_diagonal (G : Graph) (A : Finset Offer) (hA : ∀ t ∈ A,Eligible G t) (e : Edge) :
    degreeGateWalk2 G.toFinset A e e = 2*degreeGateIncDegree A e := by
  classical
  rw [degree_gate_walk2_exact_card]
  have he : (G.toFinset.filter fun g => degreeGateAdjWitness A e g ∧ degreeGateAdjWitness A e g) =
      degreeGateAdjRoster A e := by
    ext g
    rw [mem_filter,degree_gate_mem_adj_roster]
    exact ⟨fun h => h.2.1, fun h => ⟨degree_gate_adj_roster_subset G A hA e
      ((degree_gate_mem_adj_roster A e g).mpr h),h,h⟩⟩
  rw [he,degree_gate_adj_roster_card,degreeGateIncDegree,Nat.cast_mul,Nat.cast_ofNat]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
