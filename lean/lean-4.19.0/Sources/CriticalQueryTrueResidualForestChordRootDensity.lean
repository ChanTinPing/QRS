module

public import CriticalQueryTrueResidualForestChordMarginal
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*} [DecidableEq X]

/-- The uniform-host likelihood ratio of the actual root of a homomorphism
forest: the sibling count and the deterministic scaling both cancel. -/
theorem forest_actual_root_density (H : Finset X) (G : SimpleGraph X) (D : ℝ) (c s : ForestShape)
    (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hd : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hS : 0<(forestLabelings H G (.cons c s) none).card) (x : X) (hx : x∈H) :
    let A := forestAdjMatrix G
    let B := forestBranchPsi H (forestHostStationary H A) (forestHostTransition H A) (forestHostField H A D) c
    (H.card:ℝ) *
      ((((forestLabelings H G (.cons c s) none).filter (fun a=>forestLabelRoot a=x)).card:ℝ) /
        ((forestLabelings H G (.cons c s) none).card:ℝ)) =
      B x / forestExpect H (fun _=>1/(H.card:ℝ)) B := by
  classical
  dsimp only
  let A := forestAdjMatrix G
  let B := forestBranchPsi H (forestHostStationary H A) (forestHostTransition H A) (forestHostField H A D) c
  change _ = B x / forestExpect H (fun _=>1/(H.card:ℝ)) B
  have hA : ∀ x∈H,∀ y∈H,0≤A x y := by
    intro x _ y _
    unfold A forestAdjMatrix
    split <;> norm_num
  obtain ⟨b,hb,hb'⟩ := forest_host_raw_row_factor H A D c hD hN hA hd hav
  change ∀ x∈H,forestHostHom H A c x=b*B x at hb'
  have hH : forestAllowed H G none=H := by
    apply Finset.filter_eq_self.mpr
    intro x _
    trivial
  rw [forest_labelings_root_fiber_probability H G c s none x hS,hH,ite_eq_left hx]
  change (H.card:ℝ)*(forestHostHom H A c x / (∑ y∈H,forestHostHom H A c y))=_
  rw [hb' x hx,sum_congr rfl hb',←mul_sum,mul_div_mul_left _ _ hb.ne']
  unfold forestExpect
  rw [←mul_sum,one_div,←div_eq_inv_mul,mul_div_assoc',div_div_eq_mul_div, mul_comm]

end
end JSP960.CriticalQuery.FixedSample
