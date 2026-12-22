module

public import CriticalQueryTrueResidualForestActualEditOmission
public import CriticalQueryActualLateOrderedHoleSplice
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section
variable {V E X : Type*} [Fintype V] [DecidableEq V] [DecidableEq X]

theorem residual_closed_hole_nest (G : SimpleGraph X) [DecidableRel G.Adj] (R P Q : Finset X) :
    residualClosedHole G (residualClosedHole G R P) Q=residualClosedHole G R (P∪Q) := by
  ext v
  simp only [mem_residualClosedHole_iff,mem_union,not_or]
  constructor
  · rintro ⟨⟨hr,hp,hP⟩,hq,hQ⟩
    exact ⟨hr,⟨hp,hq⟩,fun w h=>h.elim (hP w) (hQ w)⟩
  · rintro ⟨hr,⟨hp,hq⟩,h⟩
    exact ⟨⟨hr,hp,fun w hw=>h w (Or.inl hw)⟩,hq,fun w hw=>h w (Or.inr hw)⟩

theorem residual_closed_hole_disjoint_removed (G : SimpleGraph X) [DecidableRel G.Adj] (R P : Finset X) :
    Disjoint (residualClosedHole G R P) P := by
  apply Finset.disjoint_left.mpr
  intro y hy
  exact ((mem_residualClosedHole_iff G R P y).mp hy).2.1

/-- The actual edit hole formed on the late residual roster is exactly the
closed hole of the entire original sample with the touched local labels
omitted. Already processed labels and all fixed cyclic labels both live in
the frozen set. No distributional statement after conditioning is needed
to apply the original whole-sample good-hole estimate. -/
theorem forest_actual_edit_original_whole_sample (a b : E→V) (R frozen : Finset X)
    (G : SimpleGraph X) [DecidableRel G.Adj] (S T : Finset E) (f : V→X)
    (hInj : Function.Injective f) (hRoster : ∀ v,f v∈residualClosedHole G R frozen) :
    let Z := frozen∪(univ : Finset V).image f
    let J := (forestEditRegion a b S T).image f
    J⊆Z ∧ J.card=(forestEditRegion a b S T).card ∧
    forestPhysicalEditHole a b (residualClosedHole G R frozen) G S T f=
      residualClosedHole G R (Z\J) := by
  classical
  dsimp only
  obtain ⟨hJ,hJc,hH⟩:=forest_physical_edit_hole_is_omission a b (residualClosedHole G R frozen) G S T f hInj
  refine ⟨hJ.trans subset_union_right,hJc,?_⟩
  rw [hH,residual_closed_hole_nest]
  congr 1
  ext x
  have hDis : x∈frozen→x∉(forestEditRegion a b S T).image f := by
    intro hx hxJ
    obtain ⟨v,_,rfl⟩:=mem_image.mp hxJ
    exact (disjoint_left.mp (residual_closed_hole_disjoint_removed G R frozen) (hRoster v)) hx
  simp only [mem_union,mem_sdiff]
  constructor
  · rintro (h|h)
    · exact ⟨Or.inl h,hDis h⟩
    · exact ⟨Or.inr h.1,h.2⟩
  · rintro ⟨h,h'⟩
    exact h.imp id (fun h''=>⟨h'',h'⟩)

/-- If the original sample's estimates hold uniformly over all allowed
omissions, they hold for this conditioned late edit with no dividing by
the probability of the observed fine trace or cyclic bag. -/
theorem forest_actual_edit_use_whole_sample_guard (a b : E→V) (R frozen : Finset X)
    (G : SimpleGraph X) [DecidableRel G.Adj] (S T : Finset E) (f : V→X)
    (hInj : Function.Injective f) (hRoster : ∀ v,f v∈residualClosedHole G R frozen)
    (K : ℕ) (hSize : (forestEditRegion a b S T).card≤K)
    (guard : Finset X→Prop)
    (hGood : ∀ J⊆frozen∪(univ : Finset V).image f,J.card≤K →
      guard (residualClosedHole G R ((frozen∪(univ : Finset V).image f)\J))) :
    guard (forestPhysicalEditHole a b (residualClosedHole G R frozen) G S T f) := by
  obtain ⟨hJ,hJc,hH⟩:=forest_actual_edit_original_whole_sample a b R frozen G S T f hInj hRoster
  rw [hH]
  exact hGood _ hJ (hJc ▸ hSize)

end
end JSP960.CriticalQuery.Predictable

