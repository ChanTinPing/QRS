module

public import CriticalQueryTrueResidualForestSpectralCubeTotal
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}
theorem forest_signed_operator_of_cube_and_var (H : Finset X) (A : X→X→ℝ)
    (D V L : ℝ) (hN : 0<(H.card:ℝ))
    (hSym : ∀ x∈H,∀ y∈H,A x y=A y x)
    (hvar : forestUniformMean H (fun x=>(forestHostDegree H A x-D)^2)≤V)
    (hF : forestFrobSq H (fun x y=>forestKernelCube H A x y-D^3/(H.card:ℝ))≤L^6)
    (f : X→ℝ) :
    forestSq H (forestKernelApply H (fun x y=>A x y-D/(H.card:ℝ)) f) ≤
      2*(L^2+V)*forestSq H f := by
  let n := (H.card:ℝ)
  let u := forestUniformMean H f
  let f0 := fun x=>f x-u
  let g := forestKernelApply H A f0
  let h := fun x=>u*(forestHostDegree H A x-D)
  have hf0 := forest_uniform_demean_sq H f hN
  have hg : forestSq H g≤L^2*forestSq H f :=
    (forest_zero_mean_operator_of_cube H A hSym f0 hf0.1 (D^3/n) L hF).trans
      (mul_le_mul_of_nonneg_left hf0.2 (sq_nonneg _))
  have hm : n*u^2≤forestSq H f := by
    have h := forest_uniform_mean_square H f hN
    change u^2 ≤ forestSq H f/n at h
    rw [mul_comm]
    exact (le_div_iff₀ hN).mp h
  have hV : 0≤V := (div_nonneg (sum_nonneg (fun x _=>sq_nonneg (forestHostDegree H A x-D))) hN.le).trans hvar
  have hh : forestSq H h≤V*forestSq H f := by
    change (∑ x∈H,(u*(forestHostDegree H A x-D))^2)≤_
    simp_rw [mul_pow,←mul_sum]
    have hs : (∑ x∈H,(forestHostDegree H A x-D)^2)≤V*n := (div_le_iff₀ hN).mp hvar
    exact (mul_le_mul_of_nonneg_left hs (sq_nonneg u)).trans
      ((show u^2*(V*n)=V*(n*u^2) by ring).le.trans (mul_le_mul_of_nonneg_left hm hV))
  have he : ∀ x,forestKernelApply H (fun x y=>A x y-D/n) f x = g x+h x := by
    intro x
    change (∑ y ∈ H,(A x y-D/n)*f y) =
      (∑ y ∈ H,A x y*(f y-u))+u*(forestHostDegree H A x-D)
    have hu : D/n*(∑ y ∈ H,f y)=D*u := by unfold u forestUniformMean n; ring
    simp only [forestHostDegree,sub_mul,mul_sub,sum_sub_distrib,←sum_mul,←mul_sum,hu]
    ring
  change forestSq H (forestKernelApply H (fun x y=>A x y-D/n) f)≤_
  unfold forestSq
  simp only [he]
  calc
    _ ≤ ∑ x ∈ H,2*((g x)^2+(h x)^2) :=
      sum_le_sum (fun x hx=>by nlinarith only [sq_nonneg (g x-h x)])
    _ = 2*(forestSq H g+forestSq H h) := by simp only [forestSq,←mul_sum,sum_add_distrib]
    _ ≤ 2*(L^2*forestSq H f+V*forestSq H f) :=
      mul_le_mul_of_nonneg_left (add_le_add hg hh) (by norm_num)
    _ = _ := by simp only [forestSq]; ring

theorem forest_centered_cube_frob_of_trace (H : Finset X) (A : X→X→ℝ)
    (D : ℝ) (hD : 0≤D) (hN : 0<(H.card:ℝ))
    (hsym : ∀ x∈H,∀ y∈H,A x y=A y x)
    (hSum : ∑ x ∈ H,forestHostDegree H A x=(H.card:ℝ)*D)
    (hTrace : forestClosedSixMass H A≤(2*D)^6) :
    forestFrobSq H (fun x y=>forestKernelCube H A x y-D^3/(H.card:ℝ))≤
      forestClosedSixMass H A-D^6 := by
  let C := forestKernelCube H A
  let n := (H.card:ℝ)
  let u := D^3/n
  have hsum := forest_cube_total_lower_of_trace H A D hD hsym hSum hTrace
  have he : forestFrobSq H (fun x y=>C x y-u) =
      forestFrobSq H C - 2*u*(∑ x ∈ H,∑ y ∈ H,C x y)+n^2*u^2 := by
    unfold forestFrobSq
    have hpoint : ∀ x y,(C x y-u)^2=C x y^2-2*u*C x y+u^2 := fun x y=>by ring
    simp only [hpoint,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul]
    unfold n
    ring
  have hconst : n^2*u^2=D^6 := by unfold u; field_simp [show n ≠ 0 from hN.ne']; ring
  have hcross : 2*u*(n*D^3)=2*D^6 := by
    unfold u
    field_simp [show n ≠ 0 from hN.ne']
    ring
  have ht : 0≤2*u := by unfold u n; positivity
  change forestFrobSq H (fun x y=>C x y-u) ≤ forestClosedSixMass H A-D^6
  rw [he,hconst,forest_closed_six_is_frob H A hsym]
  have hmain := mul_le_mul_of_nonneg_left hsum ht
  change 2*u*(n*D^3)≤2*u*(∑ x∈H,∑ y∈H,C x y) at hmain
  rw [hcross] at hmain
  linarith only [hmain]

theorem forest_spectral_of_excess_on_mean_good (H : Finset X) (G : SimpleGraph X)
    (d a : ℝ) (hd : 0<d) (ha : 0<a) (ha1 : a≤1/16) (hN : 0<(H.card:ℝ))
    (hD : d/2≤forestActualMeanDegree H G)
    (hEx : forestClosedSixMass H (forestAdjMatrix G)-(forestActualMeanDegree H G)^6≤a*d^6) :
    forestSpectralOpOK H G (13*d^2*a^(1/3:ℝ)) := by
  let D := forestActualMeanDegree H G
  let A := forestAdjMatrix G
  let L := d*a^(1/6:ℝ)
  have hD0 : 0<D := (half_pos hd).trans_le hD
  have hL6 : L^6 = d^6*a := by
    have he : (a^(1/6:ℝ))^6=a := by
      rw [←Real.rpow_natCast,←Real.rpow_mul ha.le]
      norm_num
    rw [show L=d*a^(1/6:ℝ) from rfl,mul_pow,he]
  have hL2 : L^2 = d^2*a^(1/3:ℝ) := by
    have he : (a^(1/6:ℝ))^2=a^(1/3:ℝ) := by
      rw [←Real.rpow_natCast,←Real.rpow_mul ha.le]
      norm_num
    rw [show L=d*a^(1/6:ℝ) from rfl,mul_pow,he]
  have hs : ∀ x ∈ H,∀ y ∈ H,A x y=A y x :=
    fun x _ y _=>forest_adj_matrix_symm G x y
  have hSum := forest_actual_mean_degree_eq H G hN
  have h₆ : a*d^6≤(2*D)^6-D^6 := by
    have hH : d^6≤(2*D)^6 := pow_le_pow_left₀ hd.le (by linarith only [hD]) _
    have hZ := mul_le_mul_of_nonneg_right ha1 (pow_nonneg hd.le 6)
    linarith only [hH,hZ,show (2*D)^6=64*D^6 by ring,pow_nonneg hD0.le 6]
  have hTrace : forestClosedSixMass H A≤(2*D)^6 := by
    change forestClosedSixMass H A-D^6≤a*d^6 at hEx
    linarith only [hEx,h₆]
  have hF := (forest_centered_cube_frob_of_trace H A D hD0.le hN hs hSum hTrace).trans hEx
  have hV : forestUniformMean H (fun x=>(forestHostDegree H A x-D)^2)≤(16/3)*a*d^2 := by
    let V := forestUniformMean H (fun x=>(forestHostDegree H A x-D)^2)
    have hV0 : 0≤V := div_nonneg (sum_nonneg (fun _ _=>sq_nonneg _)) hN.le
    have hQ := (forest_degree_var_mul_of_sixth H A D hN hs hSum).trans hEx
    change 3*D^4*V≤a*d^6 at hQ
    have h₄ : (d/2)^4≤D^4 := pow_le_pow_left₀ (half_pos hd).le hD 4
    have hR := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₄ (by norm_num : 0≤(3:ℝ))) hV0).trans hQ
    apply (mul_le_mul_left (show 0<3*(d/2)^4 by positivity)).mp
    convert hR using 1
    ring
  have haR : a≤a^(1/3:ℝ) := by
    calc
      a = a^(1:ℝ) := (Real.rpow_one a).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge ha (ha1.trans (by norm_num)) (by norm_num)
  intro f
  have h := forest_signed_operator_of_cube_and_var H A D ((16/3)*a*d^2) L hN hs hV (by rw [hL6]; linarith only [hF]) f
  refine h.trans ?_
  rw [hL2]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun _ _=>sq_nonneg _))
  have haR' := mul_le_mul_of_nonneg_right haR (sq_nonneg d)
  linarith only [haR',mul_nonneg (sq_nonneg d) (show 0≤a^(1/3:ℝ) by positivity)]
end
end JSP960.CriticalQuery.FixedSample
