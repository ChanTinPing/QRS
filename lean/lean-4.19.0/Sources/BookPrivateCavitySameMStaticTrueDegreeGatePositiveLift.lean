module

public import BookPrivateCavitySameMStaticTrueDegreeGatePositiveGeometry
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_canonical_pair_cases (a b c d : ℕ)
    (h : canonicalEdge a b=canonicalEdge c d) : (a=c∧b=d)∨(a=d∧b=c) := by
  rcases le_total a b with h1|h1 <;> rcases le_total c d with h2|h2
  · exact Or.inl (by simpa [canonicalEdge,min_eq_left h1,max_eq_right h1,min_eq_left h2,max_eq_right h2] using h)
  · exact Or.inr (by simpa [canonicalEdge,min_eq_left h1,max_eq_right h1,min_eq_right h2,max_eq_left h2] using h)
  · have H : b=c∧a=d := by
      simpa [canonicalEdge,min_eq_right h1,max_eq_left h1,min_eq_left h2,max_eq_right h2] using h
    exact Or.inr ⟨H.2,H.1⟩
  · have H : b=d∧a=c := by
      simpa [canonicalEdge,min_eq_right h1,max_eq_left h1,min_eq_right h2,max_eq_left h2] using h
    exact Or.inl ⟨H.2,H.1⟩

def degreeGateEdgeVertices (F : Finset Edge) : Finset ℕ :=
  F.biUnion fun e=>{e.1,e.2}

theorem degree_gate_paint_edge_lift (F : Finset Edge) (φ : ℕ→ℕ)
    (hi : Set.InjOn φ ↑(degreeGateEdgeVertices F)) (hOrd : ∀ e∈F,e.1<e.2)
    (a b : ℕ) (ha : a∈degreeGateEdgeVertices F) (hb : b∈degreeGateEdgeVertices F)
    (h : canonicalEdge (φ a) (φ b)∈F.image (degreeGatePaintEdge φ)) :
    canonicalEdge a b∈F := by
  obtain ⟨r,hr,hrEq⟩ := mem_image.mp h
  have hr1 : r.1∈degreeGateEdgeVertices F := mem_biUnion.mpr ⟨r,hr,by simp⟩
  have hr2 : r.2∈degreeGateEdgeVertices F := mem_biUnion.mpr ⟨r,hr,by simp⟩
  have H := degree_gate_canonical_pair_cases (φ r.1) (φ r.2) (φ a) (φ b) hrEq
  rcases H with ⟨h1,h2⟩|⟨h1,h2⟩
  · have hA := hi hr1 ha h1
    have hB := hi hr2 hb h2
    rw [←hA,←hB]
    exact Prod.eta r ▸ (by simpa [canonicalEdge,min_eq_left (hOrd r hr).le,max_eq_right (hOrd r hr).le] using hr)
  · have hA := hi hr1 hb h1
    have hB := hi hr2 ha h2
    rw [←hA,←hB]
    exact Prod.eta r ▸ (by simpa [canonicalEdge,min_eq_right (hOrd r hr).le,max_eq_left (hOrd r hr).le] using hr)

theorem degree_gate_paint_image_vertex (F : Finset Edge) (φ : ℕ→ℕ) (a b : ℕ)
    (h : canonicalEdge a b∈F.image (degreeGatePaintEdge φ)) :
    (∃ x∈degreeGateEdgeVertices F,φ x=a)∧(∃ x∈degreeGateEdgeVertices F,φ x=b) := by
  obtain ⟨r,hr,hrEq⟩ := mem_image.mp h
  have h₁ : r.1∈degreeGateEdgeVertices F := mem_biUnion.mpr ⟨r,hr,by simp⟩
  have h₂ : r.2∈degreeGateEdgeVertices F := mem_biUnion.mpr ⟨r,hr,by simp⟩
  rcases degree_gate_canonical_pair_cases (φ r.1) (φ r.2) a b hrEq with ⟨ha,hb⟩|⟨hb,ha⟩
  · exact ⟨⟨r.1,h₁,ha⟩,⟨r.2,h₂,hb⟩⟩
  · exact ⟨⟨r.2,h₂,ha⟩,⟨r.1,h₁,hb⟩⟩
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
