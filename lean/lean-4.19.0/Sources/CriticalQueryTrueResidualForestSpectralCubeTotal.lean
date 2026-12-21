module

public import CriticalQueryTrueResidualForestSpectralTraceVariance
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

theorem forest_cube_total_degree_decomp (H : Finset X) (A : X→X→ℝ) (D : ℝ)
    (hSym : ∀ x∈H,∀ y∈H,A x y=A y x)
    (hSum : ∑ x ∈ H,forestHostDegree H A x=(H.card:ℝ)*D) :
    let g := fun x=>forestHostDegree H A x-D
    ∑ x∈H,∑ y∈H,forestKernelCube H A x y =
      (H.card:ℝ)*D^3+2*D*forestSq H g+forestInner H g (forestKernelApply H A g) := by
  let d := forestHostDegree H A
  let g := fun x=>d x-D
  let e : X→ℝ := fun _=>1
  let B := forestKernelApply H A
  have he : B e=d := by ext x; simp [B,e,d,forestKernelApply,forestHostDegree]
  have hG : ∑ x∈H,g x=0 := by simp [g,sum_sub_distrib,hSum,d,nsmul_eq_mul]
  have hGD : forestInner H g d=forestSq H g := by
    have hD : ∀ x,d x=g x+D := fun x=>by unfold g; ring
    calc
      _=∑ x∈H,((g x)^2+g x*D) := by
        apply sum_congr rfl
        intro x hx
        conv_lhs => rw [hD x]
        ring
      _=_ := by simp only [sum_add_distrib,←sum_mul,hG,zero_mul,add_zero,forestSq]
  have hB (x : X) : B d x=B g x+D*d x := by
    change (∑ y∈H,A x y*d y)=(∑ y∈H,A x y*(d y-D))+D*(∑ y∈H,A x y)
    simp only [mul_sub,sum_sub_distrib,←sum_mul]
    ring
  have hII : (∑ x∈H,∑ y∈H,forestKernelCube H A x y)=forestInner H d (B d) := by
    have hC (x : X) : (∑ y∈H,forestKernelCube H A x y)=B (B (B e)) x := by
      have h := forest_kernel_cube_apply H A e x
      simpa only [e,B,forestKernelApply,mul_one,forestKernelIterate] using h
    simp_rw [hC,he]
    have hS := (forest_inner_symmetric_kernel H A hSym e (B (B e))).symm
    change forestInner H e (B (B (B e)))=forestInner H (B e) (B (B e)) at hS
    rw [he] at hS
    simpa only [forestInner,e,one_mul] using hS
  change _ = (H.card:ℝ)*D^3+2*D*forestSq H g+forestInner H g (B g)
  rw [hII]
  have hS := forest_inner_symmetric_kernel H A hSym e g
  change forestInner H (B e) g=forestInner H e (B g) at hS
  rw [he] at hS
  have hBsum : ∑ x∈H,B g x=forestSq H g := by
    simp only [forestInner,e,one_mul] at hS
    rw [←hS,←hGD]
    exact sum_congr rfl (fun x _=>mul_comm _ _)
  calc
    _ = ∑ x∈H,(D^2*d x+D*g x*d x+D*B g x+g x*B g x) := by
      unfold forestInner
      apply sum_congr rfl
      intro x _
      rw [hB]
      unfold g
      ring
    _ = _ := by
      have hK : (∑ x∈H,D*g x*d x)=D*forestSq H g := by
        rw [←hGD,forestInner,mul_sum]
        exact sum_congr rfl (fun _ _=>by ring)
      simp only [sum_add_distrib,hK,←mul_sum,hBsum,d,hSum,forestInner]
      ring

theorem forest_cube_total_lower_of_trace (H : Finset X) (A : X→X→ℝ) (D : ℝ)
    (hD : 0≤D) (hSym : ∀ x∈H,∀ y∈H,A x y=A y x)
    (hSum : ∑ x ∈ H,forestHostDegree H A x=(H.card:ℝ)*D)
    (hTrace : forestClosedSixMass H A≤(2*D)^6) :
    (H.card:ℝ)*D^3≤∑ x∈H,∑ y∈H,forestKernelCube H A x y := by
  let g := fun x=>forestHostDegree H A x-D
  let Z := forestSq H g
  let U := forestInner H g (forestKernelApply H A g)
  have hZ : 0≤Z := sum_nonneg (fun _ _=>sq_nonneg _)
  have hV := forest_operator_of_trace H A hSym (2*D) hTrace g
  have hW := (forest_inner_square H g (forestKernelApply H A g)).trans (mul_le_mul_of_nonneg_left hV hZ)
  have hW' : U^2≤(2*D*Z)^2 := hW.trans_eq (by unfold Z; ring)
  have hh : - (2*D*Z)≤U := (abs_le.mp (sq_le_sq.mp hW' |>.trans_eq
    (abs_of_nonneg (by positivity : 0≤2*D*Z)))).1
  rw [forest_cube_total_degree_decomp H A D hSym hSum]
  change _ ≤ _+2*D*Z+U
  linarith only [hh]
end
end JSP960.CriticalQuery.FixedSample
