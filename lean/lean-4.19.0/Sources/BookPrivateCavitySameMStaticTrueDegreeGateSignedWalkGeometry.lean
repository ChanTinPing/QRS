module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedIncidence
public import BookPrivateCavitySameMStaticTrueDegreeGateHostWordCode
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

def degreeGateAdjWitness (A : Finset Offer) (e f : Edge) : Prop :=
  e≠f ∧ ∃ t∈A,e∈t.edges ∧ f∈t.edges

theorem degree_gate_adj_witness_symm (A : Finset Offer) (e f : Edge) :
    degreeGateAdjWitness A e f ↔ degreeGateAdjWitness A f e := by
  unfold degreeGateAdjWitness
  constructor <;> rintro ⟨hne,t,ht,he,hf⟩ <;> exact ⟨Ne.symm hne,t,ht,hf,he⟩

theorem degree_gate_adj_is_indicator (A : Finset Offer) (e f : Edge) :
    degreeGateTriangleAdj A e f = if degreeGateAdjWitness A e f then 1 else 0 := by
  classical
  by_cases h : e=f
  · simp [degreeGateAdjWitness,degreeGateTriangleAdj,h]
  · unfold degreeGateTriangleAdj
    rw [ite_eq_right h]
    let B := A.filter fun t=>e∈t.edges ∧ f∈t.edges
    have hu (t u : Offer) (ht : t∈B) (hU : u∈B) : t=u := by
      obtain ⟨_,h1,h2⟩ := mem_filter.mp ht
      obtain ⟨_,h3,h4⟩ := mem_filter.mp hU
      exact offer_eq_of_two_edges h h1 h2 h3 h4
    by_cases hh : degreeGateAdjWitness A e f
    · obtain ⟨_,t,ht,hE,hF⟩ := hh
      have htB : t∈B := mem_filter.mpr ⟨ht,hE,hF⟩
      have he : B={t} := by
        ext u
        simp only [mem_singleton]
        exact ⟨fun hu' => hu _ _ hu' htB, fun H => H.symm ▸ htB⟩
      change (B.card:ℝ) = _
      rw [ite_eq_left ⟨h,t,ht,hE,hF⟩,he]
      simp
    · have he : B=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro t ht
        obtain ⟨htA,hE,hF⟩ := mem_filter.mp ht
        exact hh ⟨h,t,htA,hE,hF⟩
      change (B.card:ℝ) = _
      simp [he,hh]

theorem degree_gate_adj_witness_neighbors (G : Graph) (A : Finset Offer)
    (hA : ∀ t ∈ A, Eligible G t) (x y : ℕ) (f : Edge)
    (H : degreeGateAdjWitness A (canonicalEdge x y) f) :
    ∃ z, z≠x ∧ z≠y ∧ canonicalEdge x z∈G ∧ canonicalEdge y z∈G ∧
      (f=canonicalEdge x z ∨ f=canonicalEdge y z) := by
  obtain ⟨hne,t,ht,he,hf⟩ := H
  have hG := eligible_iff_edges.mp (hA t ht)
  let z := degreeGateThird (canonicalEdge x y) t
  have hc := degree_gate_third_desc (canonicalEdge x y) t he
  have hrow : t.edges.toFinset.erase (canonicalEdge x y) =
      {canonicalEdge x z,canonicalEdge y z} := by
    by_cases hxy : x≤y
    · simpa [canonicalEdge,min_eq_left hxy,max_eq_right hxy,z] using hc.2.2
    · have hyx := le_of_not_ge hxy
      simpa [canonicalEdge,min_eq_right hyx,max_eq_left hyx,Finset.pair_comm,z] using hc.2.2
  have hzx : z≠x := by
    by_cases hxy : x≤y
    · simpa [canonicalEdge,min_eq_left hxy,z] using hc.1
    · have hyx := le_of_not_ge hxy
      simpa [canonicalEdge,max_eq_left hyx,z] using hc.2.1
  have hzy : z≠y := by
    by_cases hxy : x≤y
    · simpa [canonicalEdge,max_eq_right hxy,z] using hc.2.1
    · have hyx := le_of_not_ge hxy
      simpa [canonicalEdge,min_eq_right hyx,z] using hc.1
  have h1 : canonicalEdge x z∈t.edges.toFinset.erase (canonicalEdge x y) := by rw [hrow]; simp
  have h2 : canonicalEdge y z∈t.edges.toFinset.erase (canonicalEdge x y) := by rw [hrow]; simp
  have hf' : f∈t.edges.toFinset.erase (canonicalEdge x y) := mem_erase.mpr ⟨Ne.symm hne,List.mem_toFinset.mpr hf⟩
  rw [hrow] at hf'
  exact ⟨z,hzx,hzy,hG _ (List.mem_toFinset.mp (mem_of_mem_erase h1)),
    hG _ (List.mem_toFinset.mp (mem_of_mem_erase h2)),by simpa using hf'⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
