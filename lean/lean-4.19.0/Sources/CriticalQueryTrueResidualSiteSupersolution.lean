module

public import CriticalQueryTrueResidualSimplePaths
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {V : Type*} [Fintype V]

private theorem residual_log_one_add_lower {t : ℝ} (ht : 0≤t) :
    t-t^2/2≤Real.log (1+t) := by
  apply le_trans _ (Real.le_log_one_add_of_nonneg ht)
  apply (le_div_iff₀ (by positivity : 0<t+2)).mpr
  nlinarith only [mul_nonneg (sq_nonneg t) ht]

/-- Uniform positive supersolution for a finite multitype site
branching process. Uses the Perron-weighted row gap, not p times the
maximum host degree. Constants are numerical and independent of the hole. -/
theorem residual_site_mgf_supersolution
    (G : SimpleGraph V) [DecidableRel G.Adj] (p δ : ℝ) (hp : 0≤p) (hδ : 0≤δ)
    (φ : V→ℝ) (hφ : ∀ x,1/2≤φ x ∧ φ x≤2)
    (hRow : ∀ x,p*(∑ y∈neighbors G x,φ y)≤(1-δ/2)*φ x) (x : V) :
    Real.exp (δ^2/256)*(∏ y∈neighbors G x,(1-p+p*(1+δ*φ y/16)))≤1+δ*φ x/16 := by
  let X := δ*φ x/16
  have hX : 0≤X := by
    unfold X
    have := (hφ x).1
    positivity
  calc
    _ ≤ Real.exp (δ^2/256)*(∏ y∈neighbors G x,Real.exp (p*δ*φ y/16)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      refine prod_le_prod₀ (fun y _=>?_) (fun y _=>?_)
      · have h : 0≤p*δ*φ y/16 := by have := (hφ y).1; positivity
        have H : 1-p+p*(1+δ*φ y/16)=1+p*δ*φ y/16 := by ring
        rw [H]
        positivity
      · have H := Real.add_one_le_exp (p*δ*φ y/16)
        linarith only [show 1-p+p*(1+δ*φ y/16)=1+p*δ*φ y/16 from by ring,H]
    _ = Real.exp (δ^2/256+(δ/16)*(p*(∑ y∈neighbors G x,φ y))) := by
      rw [←Real.exp_sum,←Real.exp_add]
      congr 1
      apply congrArg ((δ^2/256)+·)
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro y _
      ring
    _ ≤ Real.exp (X-X^2/2) := by
      apply Real.exp_le_exp.mpr
      have hR := mul_le_mul_of_nonneg_left (hRow x) (show 0≤δ/16 by positivity)
      have hφsq : (φ x)^2≤4 := by
        have hNon : 0≤φ x := (by norm_num : (0:ℝ)≤1/2).trans (hφ x).1
        exact (pow_le_pow_left₀ hNon (hφ x).2 2).trans_eq (by norm_num)
      have hLo := mul_le_mul_of_nonneg_left (hφ x).1 (sq_nonneg δ)
      have hHi := mul_le_mul_of_nonneg_left hφsq (sq_nonneg δ)
      unfold X
      nlinarith only [hR,hLo,hHi,sq_nonneg δ]
    _ ≤ 1+δ*φ x/16 := by
      have h := Real.exp_le_exp.mpr (residual_log_one_add_lower hX)
      rw [Real.exp_log (by linarith only [hX] : 0<1+X)] at h
      exact h

/-- Truncated-generation generating functions of the site branching
process, with level zero corresponding to no inspected generation. -/
def residualSiteExpIter (G : SimpleGraph V) [DecidableRel G.Adj] (p δ : ℝ) : ℕ→V→ℝ
  | 0,_ => 1
  | k+1,x => Real.exp (δ^2/256)*(∏ y∈neighbors G x,(1-p+p*residualSiteExpIter G p δ k y))

theorem residual_site_exp_iter_bounds
    (G : SimpleGraph V) [DecidableRel G.Adj] (p δ : ℝ) (hp : 0≤p) (hδ : 0≤δ)
    (φ : V→ℝ) (hφ : ∀ x,1/2≤φ x ∧ φ x≤2)
    (hRow : ∀ x,p*(∑ y∈neighbors G x,φ y)≤(1-δ/2)*φ x) (k : ℕ) :
    ∀ x,1≤residualSiteExpIter G p δ k x ∧ residualSiteExpIter G p δ k x≤1+δ*φ x/16 := by
  classical
  induction k with
  | zero =>
    intro x
    constructor
    · rfl
    · dsimp [residualSiteExpIter]
      exact le_add_of_nonneg_right (by have := (hφ x).1; positivity)
  | succ k ih =>
    intro x
    rw [residualSiteExpIter]
    have hF (y : V) : 1≤1-p+p*residualSiteExpIter G p δ k y := by
      linarith only [mul_le_mul_of_nonneg_left (ih y).1 hp]
    have hOne : 1≤(∏ y∈neighbors G x,(1-p+p*residualSiteExpIter G p δ k y)) := by
      calc
        1 = ∏ y∈neighbors G x,(1:ℝ) := by simp
        _ ≤ _ := prod_le_prod₀ (fun _ _=>zero_le_one) (fun y _=>hF y)
    have hExp : 1≤Real.exp (δ^2/256) := (Real.one_le_exp_iff).mpr (by positivity)
    refine ⟨one_le_mul_of_one_le_of_one_le hExp hOne,?_⟩
    apply le_trans _ (residual_site_mgf_supersolution G p δ hp hδ φ hφ hRow x)
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    refine prod_le_prod₀ (fun y _=>(zero_le_one : (0:ℝ)≤1).trans (hF y)) (fun y _=>?_)
    linarith only [mul_le_mul_of_nonneg_left (ih y).2 hp]

end
end JSP960.CriticalQuery.FixedSample
