module

public import TrueFourCycleIndependentOffShortCanonicalInjectivitySplit
public import TrueFourCycleIndependentOffShortPortActualCountMember
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical
noncomputable section

theorem off_short_disjoint_endpoints_iff_paint
    (F A B : Finset ℕ) (φ : ℕ→ℕ)
    (hA : A⊆F) (hB : B⊆F) (hi : Set.InjOn φ (F : Set ℕ)) :
    Disjoint A B ↔ Disjoint (A.image φ) (B.image φ) := by
  constructor
  · intro h
    apply Finset.disjoint_left.mpr
    intro y ha hb
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp ha
    obtain ⟨v,hv,he'⟩ := Finset.mem_image.mp hb
    have huv := hi (show u∈(F:Set ℕ) from hA hu)
      (show v∈(F:Set ℕ) from hB hv) (he.trans he'.symm)
    exact Finset.disjoint_left.mp h hu (huv.symm ▸ hv)
  · intro h
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp h (Finset.mem_image_of_mem φ hx) (Finset.mem_image_of_mem φ hy)

/-- Exact pullback of the formal shared-focus classifier in the
injective sector. The two charts may number the same common child
differently, and no assumption about immediate arm divergence is made. -/
theorem off_short_reroot_formal_endpoint_disjoint
    (F U A B A' B' : Finset ℕ) (φ ψ : ℕ→ℕ)
    (hA : A⊆F) (hB : B⊆F) (hA' : A'⊆U) (hB' : B'⊆U)
    (hφ : Set.InjOn φ (F:Set ℕ)) (hψ : Set.InjOn ψ (U:Set ℕ))
    (hL : A.image φ=A'.image ψ) (hR : B.image φ=B'.image ψ) :
    Disjoint A B ↔ Disjoint A' B' := by
  rw [off_short_disjoint_endpoints_iff_paint F A B φ hA hB hφ,hL,hR]
  exact (off_short_disjoint_endpoints_iff_paint U A' B' ψ hA' hB' hψ).symm

/-- Paint an unordered formal endpoint pair to the endpoints of the
literal resource edge, including the case of reversed order. -/
theorem off_short_expose_endpoints_paint (φ : ℕ→ℕ) (e : Edge) :
    ({e.1,e.2}:Finset ℕ).image φ =
      {(degreeGatePaintEdge φ e).1,(degreeGatePaintEdge φ e).2} := by
  rcases le_total (φ e.1) (φ e.2) with h|h
  · simp [degreeGatePaintEdge,JSP960.RemovalTerminalLaw.canonicalEdge,min_eq_left h,max_eq_right h]
  · simp [degreeGatePaintEdge,JSP960.RemovalTerminalLaw.canonicalEdge,min_eq_right h,max_eq_left h,Finset.pair_comm]

theorem off_short_reroot_formal_exposure_test
    (F U : Finset ℕ) (φ ψ : ℕ→ℕ) (x y x' y' : Edge)
    (hx : ({x.1,x.2}:Finset ℕ)⊆F) (hy : ({y.1,y.2}:Finset ℕ)⊆F)
    (hx' : ({x'.1,x'.2}:Finset ℕ)⊆U) (hy' : ({y'.1,y'.2}:Finset ℕ)⊆U)
    (hφ : Set.InjOn φ (F:Set ℕ)) (hψ : Set.InjOn ψ (U:Set ℕ))
    (hL : degreeGatePaintEdge φ x=degreeGatePaintEdge ψ x')
    (hR : degreeGatePaintEdge φ y=degreeGatePaintEdge ψ y') :
    Disjoint ({x.1,x.2}:Finset ℕ) {y.1,y.2} ↔ Disjoint ({x'.1,x'.2}:Finset ℕ) {y'.1,y'.2} := by
  apply off_short_reroot_formal_endpoint_disjoint F U _ _ _ _ φ ψ hx hy hx' hy' hφ hψ
  · rw [off_short_expose_endpoints_paint,off_short_expose_endpoints_paint,hL]
  · rw [off_short_expose_endpoints_paint,off_short_expose_endpoints_paint,hR]

end
end JSP960.TrueFourCycle
