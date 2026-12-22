module

public import CriticalQueryTrueResidualForestChordPathJoint
public import CriticalQueryTrueResidualForestTiltedPath
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*} [DecidableEq X]

/-- Given its physical parent label, the next path label is sampled using
the actual walk tilted by all remaining branch counts. -/
theorem forest_mark_actual_tilted_step (H : Finset X) (G : SimpleGraph X) (D : ℝ)
    (c s : ForestShape) (x y : X) (hx : x∈H) (hy : y∈H)
    (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hd : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hS : 0<(forestLabelings H G (.cons c s) (some x)).card) :
    let A := forestAdjMatrix G
    let P := forestHostTransition H A
    let C := forestBranchPsi H (forestHostStationary H A) P (forestHostField H A D) c
    forestMarkProb H G (.cons c s) (some x) (.inl ()) y = forestTiltedKernel H P C x y := by
  classical
  dsimp only
  let A := forestAdjMatrix G
  let P := forestHostTransition H A
  let C := forestBranchPsi H (forestHostStationary H A) P (forestHostField H A D) c
  change _ = forestTiltedKernel H P C x y
  have hA : ∀ x∈H,∀ y∈H,0≤A x y := by
    intro x _ y _
    unfold A forestAdjMatrix
    split <;> norm_num
  obtain ⟨b,hb,hb'⟩ := forest_host_raw_row_factor H A D c hD hN hA hd hav
  change ∀ z∈H,forestHostHom H A c z=b*C z at hb'
  have ha : ∀ z∈H, A x z * C z=if G.Adj x z then C z else 0 := by
    intro z hz
    unfold A forestAdjMatrix
    split <;> simp
  have hDen : forestKernelApply H P C x =
      (∑ z∈forestAllowed H G (some x),C z) / forestHostDegree H A x := by
    unfold forestKernelApply P forestHostTransition
    rw [sum_div]
    unfold forestAllowed
    rw [sum_filter]
    apply sum_congr rfl
    intro z hz
    rw [div_mul_eq_mul_div,ha z hz]
    by_cases h : G.Adj x z <;> simp [h]
  unfold forestMarkProb forestMarkCount
  change (((forestLabelings H G (.cons c s) (some x)).filter (fun a=>forestLabelRoot a=y)).card:ℝ) /
      ((forestLabelings H G (.cons c s) (some x)).card:ℝ) = _
  rw [forest_labelings_root_fiber_probability H G c s (some x) y hS]
  have hE : (∑ z∈forestAllowed H G (some x), forestHostHom H A c z)=
      b*(∑ z∈forestAllowed H G (some x),C z) := by
    rw [mul_sum]
    exact sum_congr rfl (fun z hz=>hb' z (mem_filter.mp hz).1)
  unfold forestTiltedKernel
  rw [hDen]
  change (if y∈forestAllowed H G (some x) then forestHostHom H A c y /
      (∑ z∈forestAllowed H G (some x),forestHostHom H A c z) else 0) = _
  rw [hE,hb' y hy,mul_div_mul_left _ _ hb.ne']
  have hmem : y∈forestAllowed H G (some x) ↔ G.Adj x y := by
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hy,h⟩⟩
  change _ = (A x y / forestHostDegree H A x)*C y /
      ((∑ z∈forestAllowed H G (some x),C z)/forestHostDegree H A x)
  rw [div_mul_eq_mul_div,div_div_div_cancel_right₀ (hd x hx).ne',ha y hy]
  by_cases h : G.Adj x y <;> simp [h,hmem]

end
end JSP960.CriticalQuery.FixedSample
