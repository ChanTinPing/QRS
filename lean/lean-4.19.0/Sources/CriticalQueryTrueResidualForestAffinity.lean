module

public import CriticalQueryPredictableHellinger
@[expose] public section

namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section
variable {α β : Type*} [Fintype α] [Fintype β]

def finiteVariance (q : FiniteLaw α) (f : α→ℝ) : ℝ :=
  (∑ x,q.mass x*(f x)^2)-(∑ x,q.mass x*f x)^2

def rootLikelihood (p q : FiniteLaw α) (x : α) : ℝ :=
  √(p.mass x/q.mass x)

theorem hsq_le_two_variance_root_likelihood (p q : FiniteLaw α)
    (hq : ∀ x,0<q.mass x) :
    hsq p q≤2*finiteVariance q (rootLikelihood p q) := by
  unfold finiteVariance rootLikelihood
  have he (x : α) : q.mass x*(√(p.mass x/q.mass x))^2=p.mass x := by
    rw [Real.sq_sqrt (div_nonneg (p.nonneg x) (q.nonneg x))]
    field_simp [(hq x).ne']
  have he' (x : α) : q.mass x*√(p.mass x/q.mass x)=√(p.mass x)*√(q.mass x) := by
    rw [Real.sqrt_div (p.nonneg x)]
    have hpos := (Real.sqrt_pos.2 (hq x)).ne'
    calc
      _ = √(p.mass x)*(q.mass x/√(q.mass x)) := by ring
      _ = _ := by rw [show q.mass x/√(q.mass x)=√(q.mass x) from
          (div_eq_iff hpos).mpr ((Real.sq_sqrt (q.nonneg x)).symm.trans (by ring))]
  simp_rw [he,he']
  rw [p.total,hsq_aff]
  have hA := aff_le_one p q
  have hA0 : 0≤aff p q := sum_nonneg (fun _ _=>by positivity)
  change 2-2*aff p q≤2*(1-(aff p q)^2)
  nlinarith only [mul_nonneg hA0 (sub_nonneg.mpr hA)]

/-- Exact exterior norm inequality, valid even when the two graph
posteriors on the shared outside-label index set differ completely. -/
theorem root_sum_squared_difference_le (a b : β→ℝ) (ha : ∀ x,0≤a x) (hb : ∀ x,0≤b x) :
    (√(∑ x,a x)-√(∑ x,b x))^2≤∑ x,(√(a x)-√(b x))^2 := by
  have hA : 0≤∑ x,a x := sum_nonneg (fun x _=>ha x)
  have hB : 0≤∑ x,b x := sum_nonneg (fun x _=>hb x)
  rw [sub_sq,Real.sq_sqrt hA,Real.sq_sqrt hB]
  simp_rw [sub_sq,Real.sq_sqrt (ha _),Real.sq_sqrt (hb _)]
  rw [sum_add_distrib,sum_sub_distrib]
  simp_rw [mul_assoc]
  rw [←mul_sum]
  have H := Real.sum_sqrt_mul_sqrt_le (univ : Finset β) ha hb
  nlinarith only [H]

end
end JSP960.CriticalQuery.Predictable
