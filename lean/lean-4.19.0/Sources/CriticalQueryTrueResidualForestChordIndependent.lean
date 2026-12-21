module

public import CriticalQueryTrueResidualForestTiltedSigned
public import CriticalQueryTrueResidualForestHostSigned
public import CriticalQueryTrueResidualForestChordCard
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

/-- Positive adjacency of two independently labelled marked components,
expressed as the actual host edge density times its normalized pair kernel.
The component endpoint densities are measured relative to the uniform host
rather than the stationary graph walk. -/
theorem forest_independent_chord_probability (H : Finset X) (A : X→X→ℝ) (D : ℝ)
    (f g : X→ℝ) (hD : D≠0) (hN : (H.card:ℝ)≠0)
    (hav : ∑ x∈H,forestHostDegree H A x=(H.card:ℝ)*D)
    (hd : ∀ x∈H,forestHostDegree H A x≠0) :
    (∑ x∈H, ∑ y∈H,(f x/(H.card:ℝ))*(g y/(H.card:ℝ))*A x y)=
       (D/(H.card:ℝ))*forestWeightedPair H (forestHostStationary H A)
         (forestHostTransition H A) f g := by
  unfold forestWeightedPair forestExpect forestKernelApply forestHostStationary forestHostTransition
  rw [hav,mul_sum]
  apply sum_congr rfl
  intro x hx
  simp only [← mul_assoc, mul_sum]
  apply sum_congr rfl
  intro y hy
  field_simp [hD,hN,hd x hx]
  ring

/-- Exact density/mean/covariance decomposition of the independent endpoint rate.
The correction from the uniform means is only their covariance with the
degree field; the two-root signed term uses centered endpoint scores. -/
theorem forest_independent_chord_decompose (H : Finset X) (w : X→ℝ) (P : X→X→ℝ)
    (f g : X→ℝ)
    (hw : ∑ x∈H,w x=1)
    (hrow : ∀ x∈H, ∑ y∈H,P x y=1)
    (hstat : ∀ y∈H, ∑ x∈H,w x*P x y=w y) :
    forestWeightedPair H w P f g - 1 =
      (forestExpect H w f-1)+(forestExpect H w g-1)+
        (forestExpect H w f-1)*(forestExpect H w g-1)+
      forestWeightedPair H w (fun x y=>P x y-w y) (fun x=>f x-1) (fun x=>g x-1) := by
  let R := fun x y=>P x y-w y
  have hr : ∀ x∈H,∑ y∈H,R x y=0 := by
    intro x hx
    dsimp [R]
    rw [sum_sub_distrib,hrow x hx,hw,sub_self]
  have hc : ∀ y∈H,∑ x∈H,w x*R x y=0 := by
    intro y hy
    dsimp [R]
    simp only [mul_sub,sum_sub_distrib,hstat y hy,←sum_mul,hw,one_mul,sub_self]
  have hshift : forestWeightedPair H w R (fun x=>f x-1) (fun x=>g x-1)=
      forestWeightedPair H w R f g := by
    unfold forestWeightedPair forestExpect forestKernelApply
    have hi : ∀ x∈H,(∑ y∈H,R x y*(g y-1))=∑ y∈H,R x y*g y := by
      intro x hx
      simp only [mul_sub,mul_one,sum_sub_distrib,hr x hx,sub_zero]
    have hrewrite : (∑ x∈H,w x*((f x-1)*∑ y∈H,R x y*(g y-1))) =
        ∑ x∈H,w x*((f x-1)*∑ y∈H,R x y*g y) :=
      sum_congr rfl (fun x hx=>by rw [hi x hx])
    change (∑ x∈H,w x*((f x-1)*∑ y∈H,R x y*(g y-1)))=_
    rw [hrewrite]
    have hj : (∑ x∈H,w x*(∑ y∈H,R x y*g y))=0 := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_eq_zero (fun y hy=>?_ )
      simp only [←mul_assoc,←sum_mul,hc y hy,zero_mul]
    simp only [fun x => (show w x*((f x-1)*∑ y∈H,R x y*g y)=
        w x*(f x*∑ y∈H,R x y*g y)-w x*(∑ y∈H,R x y*g y) from by ring),sum_sub_distrib,hj,sub_zero]
  rw [hshift,forest_weighted_pair_split]
  change forestWeightedPair H w R f g + forestExpect H w f*forestExpect H w g-1=_
  ring

end
end JSP960.CriticalQuery.FixedSample
