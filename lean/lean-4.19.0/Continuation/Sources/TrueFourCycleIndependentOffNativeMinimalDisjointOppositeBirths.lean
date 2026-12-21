module

public import TrueFourCycleIndependentOffNativeMinimalDisjointMergeSwitchCases
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- For opposite post-fork births, the linking ordinary parent y is
old at *both* literal fork exits. This does not assume that y is
a marked endpoint or stays to the end of either arm. -/
theorem off_native_opposite_birth_ordinary_parent_old
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (hUnique : degreeGateUniqueBirthTop C)
    (e f s t : Edge) (he : e∈C.graph) (hf : f∈C.graph)
    (hs₀ : s∈C.graph) (ht₀ : t∈C.graph)
    (A B : DegreeGateWord) (k x y : ℕ)
    (hE : degreeGateResourceAddress C hs e he=degreeGateResourceAddress C hs s hs₀++A)
    (hF : degreeGateResourceAddress C hs f hf=degreeGateResourceAddress C hs t ht₀++B)
    (hLenS : (degreeGateResourceAddress C hs s hs₀).length=k)
    (hLenT : (degreeGateResourceAddress C hs t ht₀).length=k)
    (hCut : ∀ j,DegreeGateSharedIndex (degreeGateResourceAddress C hs e he)
      (degreeGateResourceAddress C hs f hf) j↔j<k) :
    let X := (degreeGateAncestralBirths C hs e he).toFinset
    let Y := (degreeGateAncestralBirths C hs f hf).toFinset
    x∈degreeGateEdgeVertices (degreeGatePositiveSupport X) → s.2<x →
    y∈degreeGateEdgeVertices (degreeGatePositiveSupport Y) →
    canonicalEdge x y∈degreeGatePositiveSupport (X∪Y) →
    y≤s.2 ∧ y≤t.2 := by
  intro X Y hx hxNew hy hEdge
  have hOld (v : ℕ) (hv : v∈degreeGateEdgeVertices (degreeGatePositiveSupport X))
      (hv' : v∈degreeGateEdgeVertices (degreeGatePositiveSupport Y)) : v≤s.2 ∧ v≤t.2 :=
    off_native_actual_common_support_vertex_old_at_fork C hs hUnique e f s t he hf hs₀ ht₀
      A B k v hE hF hLenS hLenT hCut hv hv'
  have hxY : x∉degreeGateEdgeVertices (degreeGatePositiveSupport Y) :=
    fun hx' => (not_le_of_gt hxNew) (hOld x hx hx').1
  have hyX := off_native_no_ordinary_cross_suffix_edge X Y x y hxY hEdge
  exact hOld y hyX hy

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
