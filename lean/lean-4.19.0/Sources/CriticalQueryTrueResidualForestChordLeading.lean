module

public import CriticalQueryTrueResidualForestChordIndependent
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

theorem forest_independent_chord_mean_shift (H : Finset X) (w u z f : X→ℝ)
    (hu : ∑ x∈H,u x=1) (hw : ∑ x∈H,w x=1)
    (hz : ∀ x∈H,w x=u x*z x) (hf : forestExpect H u f=1) :
    forestExpect H w f-1 =
      forestExpect H u (fun x=>(z x-1)*(f x-1)) := by
  unfold forestExpect at hf ⊢
  have he : (∑ x∈H,u x*((z x-1)*(f x-1))) =
      ∑ x∈H, ((w x*f x-w x)-(u x*f x-u x)) := by
    apply sum_congr rfl
    intro x hx
    rw [hz x hx]
    ring
  rw [he]
  simp only [sum_sub_distrib,hw,hf,hu,sub_self,sub_zero]

/-- Cross-piece leading witness error: endpoint perturbations have no
first-order term alone. The mean-shift cost is degree deviation times
endpoint deviation, and the joint cost additionally has signed mixing. -/
theorem forest_independent_chord_leading (H : Finset X) (w u z : X→ℝ) (P : X→X→ℝ)
    (f g : X→ℝ) (ω : ℝ)
    (hu : ∑ x∈H,u x=1) (hw : ∑ x∈H,w x=1)
    (hz : ∀ x∈H,w x=u x*z x)
    (hu0 : ∀ x∈H,0≤u x) (hw0 : ∀ x∈H,0≤w x)
    (hf : forestExpect H u f=1) (hg : forestExpect H u g=1)
    (hrow : ∀ x∈H, ∑ y∈H,P x y=1)
    (hstat : ∀ y∈H, ∑ x∈H,w x*P x y=w y)
    (hOp : ∀ h : X→ℝ, forestL2 H w (forestKernelApply H (fun x y=>P x y-w y) h)≤ω*forestL2 H w h) :
    |forestWeightedPair H w P f g-1| ≤
      let d := forestL2 H u (fun x=>z x-1)
      let e := forestL2 H u (fun x=>f x-1)
      let k := forestL2 H u (fun x=>g x-1)
      d*e+d*k+(d*e)*(d*k)+ω*forestL2 H w (fun x=>f x-1)*forestL2 H w (fun x=>g x-1) := by
  let d := forestL2 H u (fun x=>z x-1)
  let e := forestL2 H u (fun x=>f x-1)
  let k := forestL2 H u (fun x=>g x-1)
  let v := forestExpect H w f-1
  let w' := forestExpect H w g-1
  have hv : |v|≤d*e := by
    dsimp [v,d,e]
    rw [forest_independent_chord_mean_shift H w u z f hu hw hz hf]
    exact forest_expect_cauchy H u (fun x=>z x-1) (fun x=>f x-1) hu0
  have hw' : |w'|≤d*k := by
    dsimp [w',d,k]
    rw [forest_independent_chord_mean_shift H w u z g hu hw hz hg]
    exact forest_expect_cauchy H u (fun x=>z x-1) (fun x=>g x-1) hu0
  rw [forest_independent_chord_decompose H w P f g hw hrow hstat]
  change |v+w'+v*w'+_|≤_
  have hprod : |v*w'|≤(d*e)*(d*k) := by
    rw [abs_mul]
    exact mul_le_mul hv hw' (abs_nonneg _) ((abs_nonneg _).trans hv)
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hv hw')) hprod))
    (forest_weighted_pair_bound H w _ _ _ ω hw0 hOp))

end
end JSP960.CriticalQuery.FixedSample
