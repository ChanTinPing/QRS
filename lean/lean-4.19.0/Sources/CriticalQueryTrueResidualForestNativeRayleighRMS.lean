module

public import CriticalQueryTrueResidualActualNativeLateRMS
public import CriticalQueryTrueResidualForestSixthWalk
public import CriticalQueryTrueResidualForestSignedOperator
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {X : Type*}

def forestRayleighNumerator (H : Finset X) (A : X→X→ℝ) (f : X→ℝ) : ℝ :=
  ∑ x∈H, f x*forestKernelApply H A f x

theorem forest_rayleigh_centered_bound
    (H : Finset X) (A : X→X→ℝ) (D : ℝ) (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hSym : ∀ x y,A x y=A y x)
    (hMean : ∑ x∈H,forestHostDegree H A x=(H.card:ℝ)*D)
    (hGap : ∀ f : X→ℝ, ∑ x∈H,f x=0 →
      forestRayleighNumerator H A f≤(D/2)*forestSq H f)
    (f : X→ℝ) :
    let U := ∑ x∈H,(forestHostDegree H A x-D)^2
    forestRayleighNumerator H A f≤(D+2*U/((H.card:ℝ)*D))*forestSq H f := by
  dsimp only
  let N : ℝ := H.card
  let m := (∑ x∈H,f x)/N
  let g := fun x=>f x-m
  let e := fun x=>forestHostDegree H A x-D
  let U := ∑ x∈H,(e x)^2
  let v := ∑ x∈H,g x*e x
  let S := forestSq H g
  have hm : ∑ x∈H,f x=N*m := by
    unfold m
    field_simp [hN.ne']
  have hg : ∑ x∈H,g x=0 := by
    simp only [g,sum_sub_distrib,sum_const,nsmul_eq_mul,hm,N,sub_self]
  have hSq : forestSq H f=S+N*m^2 := by
    unfold S forestSq
    have hh (x : X) : f x^2=g x^2+2*m*g x+m^2 := by unfold g; ring
    simp_rw [hh]
    simp only [sum_add_distrib,←mul_sum,hg,mul_zero,add_zero,sum_const,nsmul_eq_mul,N]
  have hSymE : ∑ x∈H,forestKernelApply H A g x=∑ x∈H,g x*forestHostDegree H A x := by
    unfold forestKernelApply forestHostDegree
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    exact sum_congr rfl (fun y _=>by rw [hSym y x,mul_comm])
  have hv : ∑ x∈H,g x*forestHostDegree H A x=v := by
    unfold v e
    simp only [mul_sub,sum_sub_distrib,←sum_mul,hg,zero_mul,sub_zero]
  have hRay : forestRayleighNumerator H A f=forestRayleighNumerator H A g+2*m*v+m^2*(N*D) := by
    have hf (x : X) : f x=g x+m := by unfold g; ring
    have hK (x : X) : forestKernelApply H A f x=
        forestKernelApply H A g x+m*forestHostDegree H A x := by
      unfold forestKernelApply forestHostDegree
      rw [mul_sum,←sum_add_distrib]
      exact sum_congr rfl (fun y _=>by unfold g; ring)
    unfold forestRayleighNumerator
    simp_rw [hK]
    conv_lhs =>
      apply_congr
      · skip
      · rw [hf]
    simp only [add_mul,mul_add,sum_add_distrib,←mul_sum,←sum_mul,hSymE,hMean,hv]
    have hv' : (∑ x∈H,g x*(m*forestHostDegree H A x))=m*v := by
      calc
        _ = ∑ x∈H,m*(g x*forestHostDegree H A x) :=
          sum_congr rfl (fun _ _=>by ring)
        _ = _ := by rw [←mul_sum,hv]
    rw [hv']
    dsimp only [N]
    ring
  have hV : v^2≤S*U := Finset.sum_mul_sq_le_sq_mul_sq H g e
  have hUS : 0≤U := sum_nonneg (fun _ _=>sq_nonneg _)
  have hC : 2*m*v≤D*S/2+2*U*m^2/D := by
    have hW := mul_le_mul_of_nonneg_left hV (sq_nonneg m)
    have h₀ : 0≤S := sum_nonneg (fun _ _=>sq_nonneg _)
    by_cases hz : S=0
    · have hv0 : v=0 := by
        rw [hz,zero_mul] at hV
        nlinarith only [hV,sq_nonneg v]
      simp only [hv0,hz,mul_zero,zero_div,zero_add]
      positivity
    · have hSp : 0<S := lt_of_le_of_ne h₀ (Ne.symm hz)
      have hA := sq_nonneg (D*S/2-m*v)
      have hA' : 2*m*v≤D*S/2+2*(m*v)^2/(D*S) := by
        have hh : 2*m*v-D*S/2≤2*(m*v)^2/(D*S) := by
          apply (le_div_iff₀ (mul_pos hD hSp)).mpr
          nlinarith only [hA]
        linarith only [hh]
      calc
        _≤_ := hA'
        _≤_ := by
          apply add_le_add_left
          apply (div_le_iff₀ (mul_pos hD hSp)).mpr
          have hEq : (2*U*m^2/D)*(D*S)=2*U*m^2*S := by field_simp; ring
          rw [hEq]
          nlinarith only [hW]
  rw [hRay,hSq]
  have hG := hGap g hg
  have hUS' : 0≤2*U/((H.card:ℝ)*D)*S := by
    refine mul_nonneg (by positivity) ?_
    exact sum_nonneg (fun _ _=>sq_nonneg _)
  have hTerm : (2*U/((H.card:ℝ)*D))*(N*m^2)=2*U*m^2/D := by
    dsimp only [N]
    field_simp [hN.ne',hD.ne']
    ring
  change forestRayleighNumerator H A g≤D/2*S at hG
  nlinarith only [hC,hG,hUS',hTerm]

theorem forest_zero_mean_rayleigh_from_compressed_norm
    (H : Finset X) (A : X→X→ℝ) (D p L : ℝ) (hL : 0≤L) (hL' : L≤D/2)
    (hNorm : ∀ f : X→ℝ,forestSq H
      (forestKernelApply H (fun x y=>A x y-p) f)≤L^2*forestSq H f)
    (f : X→ℝ) (hf : ∑ x∈H,f x=0) :
    forestRayleighNumerator H A f≤D/2*forestSq H f := by
  let k := forestKernelApply H (fun x y=>A x y-p) f
  have hk (x : X) : k x=forestKernelApply H A f x := by
    unfold k forestKernelApply
    simp only [sub_mul,sum_sub_distrib,←mul_sum,hf,mul_zero,sub_zero]
  have h1 := forest_inner_square H f k
  have hF : 0≤forestSq H f := sum_nonneg (fun _ _=>sq_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left (hNorm f) hF
  change forestSq H f*forestSq H k≤_ at h2
  have hN : |forestInner H f k|≤L*forestSq H f := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    exact h1.trans (by nlinarith only [h2])
  have h := (le_abs_self _).trans hN
  unfold forestInner at h
  simp_rw [hk] at h
  exact h.trans (mul_le_mul_of_nonneg_right hL' hF)

theorem forest_max_rayleigh_relative_variance
    (H : Finset X) (A : X→X→ℝ) (D p L lam : ℝ)
    (hD : 0<D) (hH : 0<(H.card:ℝ)) (hL : 0≤L) (hL' : L≤D/2)
    (hSym : ∀ x y,A x y=A y x)
    (hMean : ∑ x∈H,forestHostDegree H A x=(H.card:ℝ)*D)
    (hNorm : ∀ f : X→ℝ,forestSq H
      (forestKernelApply H (fun x y=>A x y-p) f)≤L^2*forestSq H f)
    (hMax : ∀ f,forestRayleighNumerator H A f≤lam*forestSq H f)
    (hAttain : ∃ f,0<forestSq H f ∧ forestRayleighNumerator H A f=lam*forestSq H f) :
    let w := (∑ x∈H,(forestHostDegree H A x-D)^2)/((H.card:ℝ)*D^2)
    D≤lam ∧ lam≤D*(1+2*w) := by
  dsimp only
  constructor
  · have h := hMax (fun _=>1)
    unfold forestRayleighNumerator forestKernelApply forestSq at h
    simp only [one_mul,mul_one,one_pow,sum_const,nsmul_eq_mul] at h
    change (∑ x∈H,forestHostDegree H A x)≤lam*(H.card:ℝ) at h
    rw [hMean,mul_comm (H.card:ℝ) D] at h
    exact le_of_mul_le_mul_right h hH
  · obtain ⟨f,hf,he⟩ := hAttain
    have h := forest_rayleigh_centered_bound H A D hD hH hSym hMean
      (forest_zero_mean_rayleigh_from_compressed_norm H A D p L hL hL' hNorm) f
    dsimp only at h
    rw [he] at h
    refine (le_of_mul_le_mul_right h hf).trans_eq ?_
    field_simp [hH.ne',hD.ne']
    ring

theorem forest_late_expected_offspring_margin
    (s n p d lam α η w : ℝ)
    (hs : 0≤s) (hn : 0<n) (hp : 0<p)
    (hα : 0<α)
    (hη : 0≤η) (hw : 0≤w)
    (hDensity : |d/n-p|≤p*η)
    (hTop : d≤lam ∧ lam≤d*(1+2*w))
    (hResidual : |s*p-(1-α)|≤α/8)
    (hSmall : η+2*(1+η)*w≤α/8) :
    |s/n*lam-s*p|≤ (s*p)*(η+2*(1+η)*w) ∧
      α/2≤1-s/n*lam ∧ 1-s/n*lam≤3*α/2 := by
  have hD := abs_le.mp hDensity
  have hLower : -(s*p)*η≤s/n*lam-s*p := by
    have h1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hTop.1 hn.le) hs
    have h2 := mul_le_mul_of_nonneg_left hD.1 hs
    simp only [div_eq_mul_inv] at h1 h2 ⊢
    nlinarith only [h1,h2]
  have hUpper : s/n*lam-s*p≤(s*p)*(η+2*(1+η)*w) := by
    have h1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hTop.2 hn.le) hs
    have h2 := mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mp hD.2) (show 0≤1+2*w by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 hs
    simp only [div_eq_mul_inv] at h1 h3 ⊢
    nlinarith only [h1,h3]
  have hB : |s/n*lam-s*p|≤(s*p)*(η+2*(1+η)*w) := by
    rw [abs_le]
    refine ⟨?_,hUpper⟩
    have h : (s*p)*η≤(s*p)*(η+2*(1+η)*w) := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (show 0≤2*(1+η)*w by positivity)) (mul_nonneg hs hp.le)
    nlinarith only [h,hLower]
  have hR := abs_le.mp hResidual
  have hsp : s*p≤1 := by linarith only [hα,hR.2]
  have hb : |s/n*lam-s*p|≤α/8 := hB.trans
    ((mul_le_mul_of_nonneg_right hsp (show 0≤η+2*(1+η)*w by positivity)).trans (by simpa using hSmall))
  have hb' := abs_le.mp hb
  exact ⟨hB,by linarith only [hb'.2,hR.2,hα],by linarith only [hb'.1,hR.1,hα]⟩

#print axioms forest_max_rayleigh_relative_variance
#print axioms forest_rayleigh_centered_bound
end
end JSP960.CriticalQuery.FixedSample

