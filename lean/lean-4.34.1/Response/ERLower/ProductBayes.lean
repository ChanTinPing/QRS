module

public import Response.ERLower.BayesProbe
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section

/-! Product reports retain exact independent posteriors before the
single star/edge legality conditioning. -/
open Finset Real Response.ER Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I]

def independentReports (K : I → X → Probe.Law Y) (x : I → X) : Probe.Law (I → Y) :=
  tensor (fun i => K i (x i))

theorem product_report_marginal (m : I → Probe.Law X) (K : I → X → Probe.Law Y) (y : I → Y) :
    (mixedLaw (tensor m) (independentReports K)).w y =
      ∏ i,(mixedLaw (m i) (K i)).w (y i) := by
  change (∑ x : I → X,(∏ i,(m i).w (x i))*(∏ i,(K i (x i)).w (y i))) =
    ∏ i,∑ x,(m i).w x*(K i x).w (y i)
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

theorem product_report_posterior (m : I → Probe.Law X) (K : I → X → Probe.Law Y) (y : I → Y)
    (hy : 0<(mixedLaw (tensor m) (independentReports K)).w y) (x : I → X) :
    (bayesReport (tensor m) (independentReports K) y).w x =
      ∏ i,(bayesReport (m i) (K i) (y i)).w (x i) := by
  apply (mul_left_cancel₀ hy.ne')
  rw [bayes_report_atom,product_report_marginal,← Finset.prod_mul_distrib]
  simp_rw [bayes_report_atom]
  change (∏ i,(m i).w (x i))*(∏ i,(K i (x i)).w (y i)) =
    ∏ i,(m i).w (x i)*(K i (x i)).w (y i)
  rw [Finset.prod_mul_distrib]

theorem product_legal_report_likelihood (m : I → Probe.Law X) (K : I → X → Probe.Law Y)
    (h : (I → X) → ℝ) (h₀ : ∀ x,0≤h x) (hh : 0<avg (tensor m) h)
    (y : I → Y) (hy : 0<(mixedLaw (tensor m) (independentReports K)).w y) :
    (mixedLaw (reweight (tensor m) h h₀ hh) (independentReports K)).w y =
      (∏ i,(mixedLaw (m i) (K i)).w (y i)) *
        avg (tensor (fun i => bayesReport (m i) (K i) (y i))) h/avg (tensor m) h := by
  rw [legal_report_likelihood,product_report_marginal]
  unfold avg
  simp_rw [product_report_posterior m K y hy]
  rfl

end Response.ERLower

#print axioms Response.ERLower.product_legal_report_likelihood
