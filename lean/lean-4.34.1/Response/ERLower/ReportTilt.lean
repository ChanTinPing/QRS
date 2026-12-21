module

public import Response.ERLower.ProductBayes
@[expose] public section

/-! Tilting a reported experiment on a legal latent event changes the
posterior by that same event, not by another sampled likelihood. -/
open Finset Real Response.ER Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
variable {X Y : Type} [Fintype X] [Fintype Y]

theorem tilted_report_posterior (m : Probe.Law X) (K : X → Probe.Law Y) (h : X → ℝ)
    (h₀ : ∀ x,0≤h x) (hh : 0<avg m h) (y : Y) (hy : 0<(mixedLaw m K).w y)
    (hpost : 0<avg (bayesReport m K y) h) (x : X) :
    (bayesReport (reweight m h h₀ hh) K y).w x =
      (bayesReport m K y).w x*h x/(avg (bayesReport m K y) h) := by
  have ha := bayes_report_atom m K y x
  have hb := bayes_report_atom (reweight m h h₀ hh) K y x
  have hp := legal_report_likelihood m K h h₀ hh y
  have hc : 0<(mixedLaw (reweight m h h₀ hh) K).w y := by
    rw [hp]
    exact div_pos (mul_pos hy hpost) hh
  apply mul_left_cancel₀ hc.ne'
  rw [hb,hp]
  change m.w x*h x/(avg m h)*(K x).w y =
      ((mixedLaw m K).w y*avg (bayesReport m K y) h/(avg m h))*
        ((bayesReport m K y).w x*h x/(avg (bayesReport m K y) h))
  calc
    _ = (m.w x*(K x).w y)*h x/(avg m h) := by ring
    _ = ((mixedLaw m K).w y*(bayesReport m K y).w x)*h x/(avg m h) := by rw [ha]
    _ = _ := by field_simp

theorem tilted_report_read (m : Probe.Law X) (K : X → Probe.Law Y) (h : X → ℝ)
    (h₀ : ∀ x,0≤h x) (hh : 0<avg m h) (y : Y) (hy : 0<(mixedLaw m K).w y)
    (hpost : 0<avg (bayesReport m K y) h) (f : X → ℝ) :
    avg (bayesReport (reweight m h h₀ hh) K y) f =
      avg (bayesReport m K y) (fun x => h x*f x)/avg (bayesReport m K y) h := by
  unfold avg
  simp_rw [tilted_report_posterior m K h h₀ hh y hy hpost]
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro x _
  simp only [avg]
  ring

end Response.ERLower

#print axioms Response.ERLower.tilted_report_read
