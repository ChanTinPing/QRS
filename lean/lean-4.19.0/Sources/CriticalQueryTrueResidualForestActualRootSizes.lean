module

public import CriticalQueryTrueResidualForestActualLocalBudget
public import CriticalQueryTrueResidualForestSliceRootBudget
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section
variable {V X : Type*} [Fintype V] [Fintype X] [DecidableEq X]

omit [Fintype X] in
/-- The least sample-neighbor-closed set from the physical exploration is
exactly the corresponding graph-theoretic component on the induced slice. -/
theorem forest_rooted_sample_induce (G : SimpleGraph X) (S : Finset X) (v : ↥S) :
    rootedSampleComponent G S v.val =
      (forestComponentVertices ((G.induce (↑S : Set X)).connectedComponentMk v)).image Subtype.val := by
  classical
  let H := G.induce (↑S : Set X)
  let C := H.connectedComponentMk v
  let R := (forestComponentVertices C).image (Subtype.val : ↥S→X)
  have hr (x : ↥S) : x.val∈R ↔ H.Reachable x v := by
    unfold R
    rw [mem_image]
    constructor
    · rintro ⟨y,hy,he⟩
      have hEq : y=x := Subtype.ext he
      subst y
      exact ConnectedComponent.eq.mp (mem_filter.mp hy).2
    · intro h
      exact ⟨x,mem_filter.mpr ⟨mem_univ _,ConnectedComponent.eq.mpr h⟩,rfl⟩
  have hv : v.val∈R := (hr v).mpr SimpleGraph.Reachable.rfl
  have hClosed : sampleNeighborClosed G S R := by
    intro x hx y hy hxy
    obtain ⟨u,_,rfl⟩:=mem_image.mp hx
    let w : ↥S := ⟨y,hy⟩
    have hu := (hr u).mp hx
    have he : H.Adj w u := hxy.symm
    exact (hr w).mpr (he.reachable.trans hu)
  apply Subset.antisymm
  · intro x hx
    exact (mem_filter.mp hx).2 R hv hClosed
  · intro x hx
    obtain ⟨u,_,rfl⟩:=mem_image.mp hx
    have hu := (hr u).mp hx
    refine mem_filter.mpr ⟨u.property,?_⟩
    intro D hD hDC
    have hWalk {a b : ↥S} (l : H.Walk a b) : a.val∈D→b.val∈D := by
      induction l with
      | nil => exact id
      | cons step rest ih =>
        intro h
        exact ih (hDC _ h _ (Subtype.property _) step)
    exact hWalk hu.symm.some hD

omit [Fintype X] in
/-- Root-size invariant under an actual injective retained labeling. -/
theorem forest_label_root_size (G : SimpleGraph X) (f : V→X) (hInj : Function.Injective f) (v : V) :
    (forestComponentVertices ((G.comap f).connectedComponentMk v)).card =
      (rootedSampleComponent G ((univ : Finset V).image f) (f v)).card := by
  classical
  let S := (univ : Finset V).image f
  let e : V≃↥S := Equiv.ofBijective (fun v=>⟨f v,mem_image_of_mem f (mem_univ _)⟩)
    ⟨fun x y h=>hInj (congrArg Subtype.val h),fun ⟨x,hx⟩=>by
      obtain ⟨v,_,rfl⟩:=mem_image.mp hx
      exact ⟨v,rfl⟩⟩
  let H := G.induce (↑S : Set X)
  let φ : G.comap f ≃g H := ⟨e,by rfl⟩
  rw [←show (e v).val=f v from rfl,forest_rooted_sample_induce G S (e v),card_image_of_injective _ Subtype.val_injective]
  apply card_bij (fun x _=>e x)
  · intro x hx
    have h : (G.comap f).Reachable x v := ConnectedComponent.eq.mp (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _,ConnectedComponent.eq.mpr (h.map φ.toHom)⟩
  · intro x _ y _ he
    exact e.injective he
  · intro x hx
    have h : H.Reachable x (e v) := ConnectedComponent.eq.mp (mem_filter.mp hx).2
    refine ⟨e.symm x,?_ ,e.apply_symm_apply x⟩
    have h' : (G.comap f).Reachable (e.symm x) (e.symm (e v)) := h.map φ.symm.toHom
    rw [e.symm_apply_apply] at h'
    exact mem_filter.mpr ⟨mem_univ _,ConnectedComponent.eq.mpr h'⟩

end
end JSP960.CriticalQuery.Predictable

