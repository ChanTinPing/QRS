module

public import CriticalQueryTrueResidualForestSpectralVariance
public import CriticalQueryTrueResidualForestTiltedEndpoint
@[expose] public section

/- Mathematical draft; requires strict Lean replay. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*} [DecidableEq X]

omit [DecidableEq X] in
theorem forest_stationary_apply_mean (H : Finset X) (A : X→X→ℝ)
    (hA : ∀ x∈H,∀ y∈H,A x y=A y x)
    (hd : ∀ x∈H,forestHostDegree H A x≠0) (f : X→ℝ) :
    forestExpect H (forestHostStationary H A)
      (forestKernelApply H (forestHostTransition H A) f) =
      forestExpect H (forestHostStationary H A) f := by
  unfold forestExpect forestKernelApply
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  have h : (∑ x∈H,forestHostStationary H A x*
      (forestHostTransition H A x y*f y))=
    (∑ x∈H,forestHostStationary H A x*forestHostTransition H A x y)*f y := by
    rw [sum_mul]
    exact sum_congr rfl (fun _ _=>by ring)
  rw [h,forest_host_stationary_exact H A hA hd y hy]

omit [DecidableEq X] in
theorem forest_centered_kernel_apply_eq_host (H : Finset X) (A : X→X→ℝ) (f : X→ℝ)
    (hf : forestExpect H (forestHostStationary H A) f=0) :
    forestKernelApply H (fun x y=>forestHostTransition H A x y-forestHostStationary H A y) f=
      forestKernelApply H (forestHostTransition H A) f := by
  funext x
  unfold forestKernelApply forestExpect at *
  simp only [sub_mul,sum_sub_distrib,hf,sub_zero]

theorem variance_gap_gives_two_sided_endpoint_mix
    (H : Finset X) (A : X→X→ℝ) (D ℓ : ℝ)
    (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hav : ∑ y∈H,forestHostDegree H A y=(H.card:ℝ)*D)
    (hmin : ∀ x∈H,D/2≤forestHostDegree H A x)
    (hA : ∀ x∈H,∀ y∈H,A x y=A y x)
    (hOp : ∀ f : X→ℝ,
      (∑ x∈H,(forestKernelApply H (fun x y=>A x y/D-1/(H.card:ℝ)) f x)^2)≤
        ℓ^2*(∑ x∈H,(f x)^2))
    (s : ℕ) (x y : X) (hx : x∈H) (hy : y∈H) :
    let v := forestUniformMean H (fun x=>(1-forestHostDegree H A x/D)^2)
    let ω := Real.sqrt (12*ℓ^2+18*v)
    |forestPathEval H (fun _=>forestHostTransition H A) (forestPoint y) s x/
      forestHostStationary H A y-1|≤
      ω^s*(2*(H.card:ℝ)) := by
  dsimp only
  let v := forestUniformMean H (fun x=>(1-forestHostDegree H A x/D)^2)
  let w := forestHostStationary H A
  let P := forestHostTransition H A
  let ω := Real.sqrt (12*ℓ^2+18*v)
  let m : ℝ := 1/(2*(H.card:ℝ))
  have hd : ∀ x∈H,0<forestHostDegree H A x := fun x hx=>(half_pos hD).trans_le (hmin x hx)
  have hZ : 0<∑ y∈H,forestHostDegree H A y := by rw [hav]; positivity
  have hm : 0<m := by dsimp [m]; positivity
  have hw : ∀ x∈H,0≤w x := fun x hx=>div_nonneg (hd x hx).le hZ.le
  have hw1 : ∑ x∈H,w x=1 := forest_host_stationary_sum H A hZ.ne'
  have hKrow : ∀ x∈H,∑ y∈H,P x y=1 :=
    fun x hx=>forest_host_transition_sum H A x (hd x hx).ne'
  have hwmin : ∀ x∈H,m≤w x := by
    intro x hx
    unfold w forestHostStationary
    rw [hav]
    have HH := div_le_div_of_nonneg_right (hmin x hx) (mul_nonneg hN.le hD.le)
    have hE : (D/2)/((H.card:ℝ)*D)=m := by dsimp [m]; field_simp; ring
    rwa [hE] at HH
  have hCon (g : X→ℝ) (hg : forestExpect H w g=0) :
      forestExpect H w (forestKernelApply H P g)=0 ∧
        forestL2 H w (forestKernelApply H P g)≤ω*forestL2 H w g := by
    refine ⟨(forest_stationary_apply_mean H A hA (fun a ha=>(hd a ha).ne') g).trans hg,?_⟩
    have HH := forest_host_spectral_transfer_variance H A D ℓ hD hN hav hmin hOp g
    rw [forest_centered_kernel_apply_eq_host H A g hg] at HH
    unfold forestL2
    exact (Real.sqrt_le_sqrt HH).trans_eq (Real.sqrt_mul (by
      have hv : 0≤v := div_nonneg (sum_nonneg (fun i _=>sq_nonneg _)) hN.le
      positivity) _)
  have hMix := forest_path_endpoint_relative H (fun _=>w) (fun _=>P) ω m
    (Real.sqrt_nonneg _) hm (fun _=>hw) (fun _=>hw1) (fun _=>hKrow) (fun _=>hCon)
    s x y hx hy (hwmin x hx) (hwmin y hy)
  have hInv : m⁻¹=2*(H.card:ℝ) := by
    dsimp [m]
    rw [one_div,inv_inv]
  change |forestPathEval H (fun _=>P) (forestPoint y) s x/w y-1|≤ω^s*(2*(H.card:ℝ))
  simpa only [div_eq_mul_inv,hInv] using hMix

#print axioms variance_gap_gives_two_sided_endpoint_mix
end
end JSP960.CriticalQuery.FixedSample

