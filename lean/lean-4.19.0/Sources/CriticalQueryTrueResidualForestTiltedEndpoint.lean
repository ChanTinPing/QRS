module

public import CriticalQueryTrueResidualForestTiltedPath
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*} [DecidableEq X]

def forestPoint (a : X) (x : X) : ℝ := if x=a then 1 else 0

theorem forest_point_expect (H : Finset X) (w f : X→ℝ) (a : X) (ha : a∈H) :
    forestExpect H w (fun x=>forestPoint a x*f x)=w a*f a := by
  unfold forestExpect forestPoint
  rw [sum_eq_single a]
  · simp
  · intro x hx hxa
    simp [hxa]
  · exact fun h=>(h ha).elim

theorem forest_centered_point_expect (H : Finset X) (w f : X→ℝ) (a : X) (ha : a∈H) :
    forestExpect H w (fun x=>(forestPoint a x-w a)*f x) =
      w a*f a-w a*forestExpect H w f := by
  unfold forestExpect
  simp only [sub_mul,mul_sub,sum_sub_distrib]
  have he := forest_point_expect H w f a ha
  unfold forestExpect at he
  dsimp only at he
  rw [he]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl (fun x hx=>by ring)

theorem forest_centered_point_l2 (H : Finset X) (w : X→ℝ) (a : X)
    (ha : a∈H) (hw1 : ∑ x∈H,w x=1) :
    forestL2 H w (fun x=>forestPoint a x-w a)≤Real.sqrt (w a) := by
  have hpoint : ∀ x,(forestPoint a x)^2=forestPoint a x := by
    intro x
    unfold forestPoint
    split_ifs <;> norm_num
  unfold forestL2
  apply Real.sqrt_le_sqrt
  calc
    forestExpect H w (fun x=>(forestPoint a x-w a)^2) =
        forestExpect H w (fun x=>(forestPoint a x-w a)*(forestPoint a x-w a)) := by simp only [pow_two]
    _ = w a*(forestPoint a a-w a)-w a*forestExpect H w (fun x=>forestPoint a x-w a) :=
      forest_centered_point_expect H w _ a ha
    _ ≤ _ := by
      have he := forest_centered_point_expect H w (fun _=>1) a ha
      simp only [mul_one,forestExpect,hw1,sub_self] at he
      change forestExpect H w (fun x=>forestPoint a x-w a)=0 at he
      rw [he,mul_zero,sub_zero,forestPoint,ite_eq_left rfl]
      nlinarith only [sq_nonneg (w a)]

/-- Entrywise relative endpoint error along an actual tilted Markov path.
Small one-point marginal masses are paid once through their lower bound. -/
theorem forest_path_endpoint_relative (H : Finset X) (μ : ℕ→X→ℝ) (K : ℕ→X→X→ℝ)
    (ω m : ℝ) (hω : 0≤ω) (hm : 0<m)
    (hw : ∀ j x,x∈H → 0≤μ j x) (hw1 : ∀ j,∑ x ∈ H,μ j x=1)
    (hKrow : ∀ j x,x∈H → ∑ y∈H,K j x y=1)
    (hK : ∀ j g,forestExpect H (μ j) g=0 →
      forestExpect H (μ (j+1)) (forestKernelApply H (K j) g)=0 ∧
        forestL2 H (μ (j+1)) (forestKernelApply H (K j) g)≤ω*forestL2 H (μ j) g)
    (k : ℕ) (x y : X) (hx : x∈H) (hy : y∈H)
    (hx0 : m≤μ k x) (hy0 : m≤μ 0 y) :
    |forestPathEval H K (forestPoint y) k x/μ 0 y-1|≤ω^k/m := by
  let f := fun z=>forestPoint y z-μ 0 y
  let g := forestPathEval H K f k
  let p := μ k x
  let q := μ 0 y
  have hp : 0<p := hm.trans_le hx0
  have hq : 0<q := hm.trans_le hy0
  have hf0 : forestExpect H (μ 0) f=0 := by
    have he := forest_centered_point_expect H (μ 0) (fun _=>1) y hy
    simp only [mul_one,forestExpect,hw1,sub_self] at he
    exact he
  have hg := forest_path_centered_contract H μ K f ω hω hf0 hK k
  have hNorm : forestL2 H (μ k) g≤ω^k*Real.sqrt q :=
    hg.2.trans (mul_le_mul_of_nonneg_left (forest_centered_point_l2 H (μ 0) y hy (hw1 0)) (pow_nonneg hω _))
  have he := forest_centered_point_expect H (μ k) g x hx
  rw [hg.1,mul_zero,sub_zero] at he
  have hc := forest_expect_cauchy H (μ k) (fun z=>forestPoint x z-μ k x) g (hw k)
  rw [he] at hc
  have hAbs : |p*g x|≤ω^k*(Real.sqrt p*Real.sqrt q) := by
    refine hc.trans ?_
    exact (mul_le_mul (forest_centered_point_l2 H (μ k) x hx (hw1 k)) hNorm
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by ring)
  let b := Real.sqrt p*Real.sqrt q
  have hb : 0<b := mul_pos (Real.sqrt_pos.2 hp) (Real.sqrt_pos.2 hq)
  have hb2 : b^2=p*q := by unfold b; rw [mul_pow,Real.sq_sqrt hp.le,Real.sq_sqrt hq.le]
  have hmB : m≤b := by
    have hh := mul_le_mul (Real.sqrt_le_sqrt hx0) (Real.sqrt_le_sqrt hy0)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [←pow_two,Real.sq_sqrt hm.le] at hh
    exact hh
  have hStep := forest_path_add_constant H K hKrow f q k x hx
  have hfAdd : (fun y=>f y+q)=forestPoint y := by funext z; exact sub_add_cancel _ _
  rw [hfAdd] at hStep
  change |forestPathEval H K (forestPoint y) k x/q-1|≤_
  rw [hStep]
  have hR : ((g x+q)/q-1)=g x/q := by field_simp [hq.ne']; ring
  rw [hR,abs_div,abs_of_pos hq]
  apply (le_div_iff₀ hm).2
  apply (mul_le_mul_iff_left₀ hb).mp
  calc
    _ = |g x| *(m*b)/q := by ring
    _ ≤ |g x| *(b*b)/q := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmB hb.le) (abs_nonneg _)) hq.le
    _ = |p*g x| := by
      rw [←pow_two,hb2,abs_mul,abs_of_pos hp]
      field_simp [hq.ne']
    _ ≤ _ := hAbs

end
end JSP960.CriticalQuery.FixedSample
