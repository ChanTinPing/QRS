module

public import ERReportActualAttachLocations
@[expose] public section

/-! A single true joint report supplies both posteriors: the old tape
for the paid drift and the fresh free-port word for the response.
Neither arm conditions an independently regenerated graph. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph
noncomputable section
namespace Response.ERLower.ReportFixed

variable {W U O : Type} [Fintype W] [Fintype U] [Fintype O]
    (q : Probe.Law W) (priorFresh : Probe.Law U) (K : W → U → Probe.Law O)

def jointOfferKernel (x : W × U) : Probe.Law O := K x.1 x.2

theorem common_offer_location_old :
    SATGraph.mix (SATGraph.joint q (fun _ => priorFresh)) (jointOfferKernel K) =
      SATGraph.mix q (fun x => SATGraph.mix priorFresh (K x)) := by
  apply law_ext
  intro f
  rw [SATGraph.avg_mix,SATGraph.avg_mix,SATGraph.avg_joint]
  simp only [jointOfferKernel,SATGraph.avg_mix]

theorem common_offer_location_fresh :
    SATGraph.mix (SATGraph.joint q (fun _ => priorFresh)) (jointOfferKernel K) =
      SATGraph.mix priorFresh (fun u => SATGraph.mix q (fun x => K x u)) := by
  apply law_ext
  intro f
  rw [SATGraph.avg_mix,SATGraph.avg_mix,SATGraph.avg_joint]
  simp only [jointOfferKernel,SATGraph.avg_mix]
  exact Probe.swap q priorFresh (fun x u => avg (K x u) f)

private theorem avg_weight (p : Probe.Law W) (f : W → ℝ) (c : ℝ) :
    avg p (fun w => f w*c) = avg p f*c := by
  simp_rw [mul_comm _ c]
  rw [Probe.scale]

/-- The old conditional belief is exactly the first hidden marginal of
the actual joint Bayesian posterior on an observed location. -/
theorem common_offer_old_posterior (o : O)
    (ho : 0 < (SATGraph.mix (SATGraph.joint q (fun _ => priorFresh)) (jointOfferKernel K)).w o) :
    push (SATGraph.posterior (SATGraph.joint q (fun _ => priorFresh)) (jointOfferKernel K) o) Prod.fst =
      SATGraph.posterior q (fun x => SATGraph.mix priorFresh (K x)) o := by
  apply law_ext
  intro f
  rw [avg_push]
  apply mul_left_cancel₀ ho.ne'
  rw [SATGraph.posterior_avg]
  conv_rhs => lhs; rw [common_offer_location_old]
  rw [SATGraph.posterior_avg,SATGraph.avg_joint]
  apply congrArg (avg q)
  funext x
  exact avg_weight priorFresh (fun u => (K x u).w o) (f x)

/-- The fresh-word conditional belief is the other marginal of the
very same joint Bayesian posterior; any free-port function can be
projected from it without a new draw of the old world. -/
theorem common_offer_fresh_posterior (o : O)
    (ho : 0 < (SATGraph.mix (SATGraph.joint q (fun _ => priorFresh)) (jointOfferKernel K)).w o) :
    push (SATGraph.posterior (SATGraph.joint q (fun _ => priorFresh)) (jointOfferKernel K) o) Prod.snd =
      SATGraph.posterior priorFresh (fun u => SATGraph.mix q (fun x => K x u)) o := by
  apply law_ext
  intro f
  rw [avg_push]
  apply mul_left_cancel₀ ho.ne'
  rw [SATGraph.posterior_avg]
  conv_rhs => lhs; rw [common_offer_location_fresh]
  rw [SATGraph.posterior_avg,SATGraph.avg_joint]
  simp only [jointOfferKernel]
  rw [Probe.swap q priorFresh (fun x u => (K x u).w o*f u)]
  apply congrArg (avg priorFresh)
  funext u
  exact avg_weight q (fun x => (K x u).w o) (f u)

omit [Fintype U] in
theorem paid_relative_is_real_posterior (M : W → Probe.Law O) (ν : Probe.Law O)
    {C : ℝ} (hC : 0 < C) (hν : ∀ o, 0 < ν.w o)
    (hM : ∀ o x, (M x).w o ≤ ν.w o*C) (o : O) :
    after q (relativeQuery M ν hC hν hM o) = SATGraph.posterior q M o := by
  have hscale : 0 < ν.w o*C := mul_pos (hν o) hC
  let f := relativeQuery M ν hC hν hM o
  let g := SATGraph.answer M o
  have mass : prob q g = (ν.w o*C)*prob q f := by
    exact emitted_mass M ν hC hν hM q o
  change after q f = after q g
  by_cases hp : 0 < prob q f
  · have hr : 0 < prob q g := by rw [mass]; positivity
    apply law_weights
    intro w
    rw [after,dite_eq_left hp,after,dite_eq_left hr]
    change q.w w * ((M w).w o / (ν.w o*C)) * (prob q f)⁻¹ =
      q.w w * (M w).w o * (prob q g)⁻¹
    rw [mass]
    field_simp [hscale.ne',hp.ne']
  · have hr : ¬0 < prob q g := by
      rw [mass]
      exact not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hscale.le (not_lt.mp hp))
    rw [after,dite_eq_right hp,after,dite_eq_right hr]

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.common_offer_old_posterior
#print axioms Response.ERLower.ReportFixed.common_offer_fresh_posterior
#print axioms Response.ERLower.ReportFixed.paid_relative_is_real_posterior
