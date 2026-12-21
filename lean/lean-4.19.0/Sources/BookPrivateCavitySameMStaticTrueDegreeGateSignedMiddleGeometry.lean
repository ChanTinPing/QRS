module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedWalkGeometry
public import BookPrivateCavitySameMStaticTrueDegreeGatePositiveLift
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_middle_for_shared_endpoint (G : Graph) (A : Finset Offer)
    (hA : ∀ t ∈ A, Eligible G t) (x y w : ℕ) (hxy : x≠y) (hxw : x≠w) (hyw : y≠w)
    (f : Edge) (hf : degreeGateAdjWitness A (canonicalEdge x y) f)
    (hg : degreeGateAdjWitness A (canonicalEdge x w) f) :
    f = canonicalEdge y w ∨
      ∃ z, f=canonicalEdge x z ∧ canonicalEdge x z∈G ∧ canonicalEdge y z∈G ∧ canonicalEdge w z∈G := by
  obtain ⟨z,hzx,hzy,hxZ,hyZ,hfz|hfz⟩ := degree_gate_adj_witness_neighbors G A hA x y f hf <;>
    obtain ⟨u,hux,huw,hxU,hwU,hfu|hfu⟩ := degree_gate_adj_witness_neighbors G A hA x w f hg
  · have he : canonicalEdge x z=canonicalEdge x u := hfz.symm.trans hfu
    rcases degree_gate_canonical_pair_cases x z x u he with ⟨_,rfl⟩|⟨h,_⟩
    · exact Or.inr ⟨z,hfz,hxZ,hyZ,hwU⟩
    · exact False.elim (hux h.symm)
  · have he : canonicalEdge x z=canonicalEdge w u := hfz.symm.trans hfu
    rcases degree_gate_canonical_pair_cases x z w u he with ⟨h,_⟩|⟨h,_⟩
    · exact False.elim (hxw h)
    · exact False.elim (hux h.symm)
  · have he : canonicalEdge y z=canonicalEdge x u := hfz.symm.trans hfu
    rcases degree_gate_canonical_pair_cases y z x u he with ⟨h,_⟩|⟨_,h⟩
    · exact False.elim (hxy h.symm)
    · exact False.elim (hzx h)
  · have he : canonicalEdge y z=canonicalEdge w u := hfz.symm.trans hfu
    rcases degree_gate_canonical_pair_cases y z w u he with ⟨h,_⟩|⟨_,rfl⟩
    · exact False.elim (hyw h)
    · exact Or.inl hfz

theorem degree_gate_middle_for_disjoint_endpoints (G : Graph) (A : Finset Offer)
    (hA : ∀ t ∈ A, Eligible G t) (x y u v : ℕ)
    (hxu : x≠u) (hxv : x≠v) (hyu : y≠u) (hyv : y≠v)
    (f : Edge) (hf : degreeGateAdjWitness A (canonicalEdge x y) f)
    (hg : degreeGateAdjWitness A (canonicalEdge u v) f) :
    f∈({canonicalEdge x u,canonicalEdge x v,canonicalEdge y u,canonicalEdge y v} : Finset Edge) := by
  obtain ⟨z,_,_,_,_,hfz|hfz⟩ := degree_gate_adj_witness_neighbors G A hA x y f hf <;>
    obtain ⟨w,_,_,_,_,hfw|hfw⟩ := degree_gate_adj_witness_neighbors G A hA u v f hg
  · rcases degree_gate_canonical_pair_cases x z u w (hfz.symm.trans hfw) with ⟨h,_⟩|⟨_,rfl⟩
    · exact False.elim (hxu h)
    · simp [hfz]
  · rcases degree_gate_canonical_pair_cases x z v w (hfz.symm.trans hfw) with ⟨h,_⟩|⟨_,rfl⟩
    · exact False.elim (hxv h)
    · simp [hfz]
  · rcases degree_gate_canonical_pair_cases y z u w (hfz.symm.trans hfw) with ⟨h,_⟩|⟨_,rfl⟩
    · exact False.elim (hyu h)
    · simp [hfz]
  · rcases degree_gate_canonical_pair_cases y z v w (hfz.symm.trans hfw) with ⟨h,_⟩|⟨_,rfl⟩
    · exact False.elim (hyv h)
    · simp [hfz]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
