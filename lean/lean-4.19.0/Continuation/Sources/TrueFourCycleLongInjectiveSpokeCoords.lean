module

public import TrueFourCycleEffectivePhysicalStarMatrix
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

abbrev LongInjectiveNeighbour (g : Graph) (u : GraphVertex g) :=
  {v : ℕ // v≠u.val ∧ edge u.val v∈g}

def longInjective_neighbour_spoke (g : Graph) (u : GraphVertex g)
    (hs : ∀ e∈g.toFinset,e.1<e.2) :
    LongInjectiveNeighbour g u ≃ effectivePhysicalSpoke g u := by
  let f (v : LongInjectiveNeighbour g u) : effectivePhysicalSpoke g u :=
    ⟨⟨edge u.val v.val,List.mem_toFinset.mpr v.property.2⟩,spoke_endpoint _ _⟩
  let p (e : effectivePhysicalSpoke g u) :=
    star_edge_offEndpoint u.val e.val.val (hs _ e.val.property) e.property
  let r (e : effectivePhysicalSpoke g u) : LongInjectiveNeighbour g u :=
    ⟨offEndpoint u.val e.val.val,(p e).2,
      (p e).1.symm ▸ List.mem_toFinset.mp e.val.property⟩
  refine ⟨f,r,?_,?_⟩
  · intro v
    exact Subtype.ext (offEndpoint_of_spoke _ _ v.property.1.symm)
  · intro e
    exact Subtype.ext (Subtype.ext (p e).1)

theorem longInjective_neighbour_link_letter (g : Graph) (u : GraphVertex g)
    (hs : ∀ e∈g.toFinset,e.1<e.2) (D : ℝ) (x z : LongInjectiveNeighbour g u)
    (h : edge x.val z.val∈g) :
    effectivePhysicalLink g u D (longInjective_neighbour_spoke g u hs x)
      (longInjective_neighbour_spoke g u hs z)=D⁻¹ := by
  have hNe : x.val≠z.val := by
    intro hEq
    have hSort := hs _ (List.mem_toFinset.mpr h)
    rw [hEq] at hSort
    simp [edge] at hSort
  change (if offEndpoint u.val (edge u.val x.val)≠offEndpoint u.val (edge u.val z.val) ∧
    edge (offEndpoint u.val (edge u.val x.val)) (offEndpoint u.val (edge u.val z.val))
      ∈g.toFinset then D⁻¹ else 0)=D⁻¹
  simp [offEndpoint_of_spoke _ _ x.property.1.symm,
    offEndpoint_of_spoke _ _ z.property.1.symm,hNe,List.mem_toFinset.mpr h]

end
end JSP960.TrueFourCycle
