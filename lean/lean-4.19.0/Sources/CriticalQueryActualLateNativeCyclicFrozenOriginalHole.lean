module

public import CriticalQueryActualLateNativeCyclicFrozenLaw
@[expose] public section

/-! The two actual exposure stages cut one and the same original host:
the far remainder excludes exactly the original neighbours of the
old processed set and the later pinned cyclic vertices. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem native_residual_closed_hole_twice
    (G : SimpleGraph V) [DecidableRel G.Adj] (U P J : Finset V) :
    residualClosedHole G (residualClosedHole G U P) J=residualClosedHole G U (P∪J) := by
  ext x
  simp only [mem_residualClosedHole_iff,mem_union,not_or]
  constructor
  · rintro ⟨⟨hU,hP,hA⟩,hJ,hB⟩
    exact ⟨hU,⟨hP,hJ⟩,fun y hy=> hy.elim (hA y) (hB y)⟩
  · rintro ⟨hU,⟨hP,hJ⟩,hA⟩
    exact ⟨⟨hU,hP,fun y hy=>hA y (Or.inl hy)⟩,
      hJ,fun y hy=>hA y (Or.inr hy)⟩

omit [Fintype V] in
theorem native_cyclic_frozen_original_hole
    (G : SimpleGraph V) [DecidableRel G.Adj] (U P : Finset V) (r : ℕ) (K : Finset ℕ)
    (e₀ : Fin r↪↥(residualClosedHole G U P)) :
    let C := nativeLabelledCycleKey r K (nativeInjectionPairs G (residualClosedHole G U P) r e₀)
    let J := (univ : Finset ↥C.1).image (fun x=>(e₀ x.val).val)
    nativeCyclicFrozenResidue G (residualClosedHole G U P) r K e₀ =
      residualClosedHole G U (P∪J) := by
  intro C J
  unfold nativeCyclicFrozenResidue
  exact native_residual_closed_hole_twice G U P J

#print axioms native_cyclic_frozen_original_hole
end
end JSP960.CriticalQuery.FixedSample

