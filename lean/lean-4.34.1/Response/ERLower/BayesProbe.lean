module

public import Response.ERLower.ObservationPrice
@[expose] public section

/-! Exact Bayesian reports and likelihoods of a legal event, including
zero-mass report atoms. Works for a star, an edge, or an arbitrary block. -/
open Finset Real Response.ER Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
variable {X Y : Type} [Fintype X] [Fintype Y]

def bayesReport (m : Probe.Law X) (K : X → Probe.Law Y) (y : Y) : Probe.Law X :=
  if hz : 0<(mixedLaw m K).w y then
    { w := fun x => m.w x*(K x).w y/(mixedLaw m K).w y
      nonneg := fun x => div_nonneg (mul_nonneg (m.nonneg x) ((K x).nonneg y)) hz.le
      total := by
        rw [← sum_div]; change (mixedLaw m K).w y/(mixedLaw m K).w y = _
        exact div_self hz.ne' }
  else m

theorem bayes_report_atom (m : Probe.Law X) (K : X → Probe.Law Y) (y : Y) (x : X) :
    (mixedLaw m K).w y*(bayesReport m K y).w x = m.w x*(K x).w y := by
  by_cases h : 0<(mixedLaw m K).w y
  · simp only [bayesReport,dif_pos h]
    field_simp
  · have hz : (mixedLaw m K).w y=0 := le_antisymm (le_of_not_gt h) ((mixedLaw m K).nonneg y)
    have h' : m.w x*(K x).w y=0 := by
      have H := single_le_sum (s:=(univ : Finset X)) (f:=fun t => m.w t*(K t).w y)
        (fun t _ => mul_nonneg (m.nonneg t) ((K t).nonneg y)) (mem_univ x)
      change m.w x*(K x).w y≤(mixedLaw m K).w y at H
      rw [hz] at H
      exact le_antisymm H (mul_nonneg (m.nonneg x) ((K x).nonneg y))
    rw [hz,zero_mul,h']

theorem bayes_calibration (m : Probe.Law X) (K : X → Probe.Law Y) (x : X) :
    avg (mixedLaw m K) (fun y => (bayesReport m K y).w x) = m.w x := by
  unfold avg
  simp_rw [bayes_report_atom]
  rw [← mul_sum,(K x).total,mul_one]

def reweight (m : Probe.Law X) (h : X → ℝ) (h₀ : ∀ x,0≤h x) (hh : 0<avg m h) : Probe.Law X where
  w x := m.w x*h x/(avg m h)
  nonneg x := div_nonneg (mul_nonneg (m.nonneg x) (h₀ x)) hh.le
  total := by
    rw [← sum_div]
    change avg m h/(avg m h)=1
    exact div_self hh.ne'

theorem legal_report_likelihood (m : Probe.Law X) (K : X → Probe.Law Y) (h : X → ℝ)
    (h₀ : ∀ x,0≤h x) (hh : 0<avg m h) (y : Y) :
    (mixedLaw (reweight m h h₀ hh) K).w y =
      (mixedLaw m K).w y*avg (bayesReport m K y) h/(avg m h) := by
  unfold mixedLaw avg
  change (∑ x,m.w x*h x/(avg m h)*(K x).w y) =
    (mixedLaw m K).w y*(∑ x,(bayesReport m K y).w x*h x)/(avg m h)
  rw [mul_sum,Finset.sum_div]
  apply sum_congr rfl
  intro x _
  rw [← mul_assoc,bayes_report_atom]
  ring

theorem bayes_support_read (m : Probe.Law X) (K : X → Probe.Law Y) {C : Type}
    (f : X → C) (r : Y → C) (h : ∀ x y,0<m.w x → 0<(K x).w y → f x=r y)
    (y : Y) (x : X) (hy : 0<(mixedLaw m K).w y) (hx : 0<(bayesReport m K y).w x) :
      f x=r y := by
  have H := (mul_pos hy hx)
  rw [bayes_report_atom] at H
  have h₁ : 0<m.w x := by
    by_contra h'
    rw [le_antisymm (le_of_not_gt h') (m.nonneg x),zero_mul] at H
    exact lt_irrefl _ H
  have h₂ : 0<(K x).w y := by
    by_contra h'
    rw [le_antisymm (le_of_not_gt h') ((K x).nonneg y),mul_zero] at H
    exact lt_irrefl _ H
  exact h x y h₁ h₂

end Response.ERLower

#print axioms Response.ERLower.bayes_calibration
#print axioms Response.ERLower.legal_report_likelihood
#print axioms Response.ERLower.bayes_support_read
