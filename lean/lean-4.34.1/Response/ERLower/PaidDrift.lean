module

public import Response.SATGraph.GlobalPins
@[expose] public section

/-! A fresh marked location may have tiny probability. Paying its
posterior drift by its own occurrence mass avoids normalizing through
any minimum answer probability. -/
open Real Finset Response.ER Response.ER.Probe Response.ER.Pins
open scoped Classical
noncomputable section
namespace Response.ERLower
open Response.SATGraph

variable {W O I J : Type} [Fintype W] [Fintype O] [Fintype I] [Fintype J]

theorem paid_binary_readout (q : Probe.Law W) (r f : Query W) :
    prob q r*|prob (after q r) f-prob q f| = |cov q f r| := by
  rw [← abs_of_nonneg (mem q r).1,← abs_mul]
  rw [mul_sub]
  change |prob q r * avg (after q r) f.bit - prob q r*prob q f|=_
  rw [bayes]
  unfold cov
  simp only [mul_comm]

variable (K : W → Probe.Law O) (ν : Probe.Law O) {C : ℝ}
    (hC : 0<C) (hν : ∀ o,0<ν.w o) (hK : ∀ o w,(K w).w o≤ν.w o*C)

def relativeQuery (o : O) : Query W where
  bit w := (K w).w o / (ν.w o*C)
  nn w := div_nonneg ((K w).nonneg o) (mul_nonneg (hν o).le hC.le)
  le w := (div_le_one (mul_pos (hν o) hC)).mpr (hK o w)

theorem emitted_mass (q : Probe.Law W) (o : O) :
    (mix q K).w o=(ν.w o*C)*prob q (relativeQuery K ν hC hν hK o) := by
  unfold mix prob
  change avg q (fun w => (K w).w o)=(ν.w o*C)*avg q (relativeQuery K ν hC hν hK o).bit
  rw [← Probe.scale]
  apply congrArg (avg q)
  funext w
  change _=(ν.w o*C)*((K w).w o / (ν.w o*C))
  rw [mul_comm (ν.w o*C),div_mul_cancel₀ _ (mul_pos (hν o) hC).ne']

def reportDrift (q : Probe.Law W) (μ : Probe.Law I) (x : I → Query W) : ℝ :=
  avg (mix q K) (fun o => avg μ (fun i =>
    |prob (after q (relativeQuery K ν hC hν hK o)) (x i)-prob q (x i)|))

theorem paid_report_readout (q : Probe.Law W) (μ : Probe.Law I) (x : I → Query W) :
    reportDrift K ν hC hν hK q μ x =
      C*avg ν (fun o => avg μ (fun i => |cov q (x i) (relativeQuery K ν hC hν hK o)|)) := by
  unfold reportDrift
  rw [← Probe.scale]
  unfold avg
  apply sum_congr rfl
  intro o _
  let r := relativeQuery K ν hC hν hK o
  change (mix q K).w o * (∑ i, μ.w i*|prob (after q r) (x i)-prob q (x i)|) =
    ν.w o*(C*(∑ i,μ.w i*|cov q (x i) r|))
  rw [emitted_mass K ν hC hν hK q o]
  change (ν.w o*C)*prob q r*(∑ i,μ.w i*|prob (after q r) (x i)-prob q (x i)|) = _
  rw [mul_assoc,mul_sum,mul_assoc]
  congr 1
  apply congrArg (fun y : ℝ => C*y)
  apply sum_congr rfl
  intro i _
  rw [← paid_binary_readout q r (x i)]
  ring

/-- A fixed bounded-likelihood observation may be made after the pins.
Its mean perturbation of local predictions is controlled under the
true emitted law, even for zero/rare individual records. -/
theorem report_drift_after_pins {μ : Probe.Law I} {pinLaw : Probe.Law J} {x : I → Query W} {y : J → Query W}
    {D : ℝ} (hcover : Covers pinLaw y μ x D) (q : Probe.Law W) (T : ℕ) {ε : ℝ} (hε : 0≤ε) :
    4*ε^3*scan pinLaw y (fun p => reportDrift K ν hC hν hK p μ x) T q≤
      C*(D+3*T*ε^4) := by
  simp_rw [paid_report_readout K ν hC hν hK]
  rw [scan_scale,scan_avg]
  have h (o : O) := hcover.local_probe T q (fun _ => relativeQuery K ν hC hν hK o) hε
  have hh := Probe.mono ν h
  rw [Probe.scale,avg_const] at hh
  rw [mul_left_comm (4*ε^3) C]
  exact mul_le_mul_of_nonneg_left hh hC.le

theorem normalized_report_drift {μ : Probe.Law I} {pinLaw : Probe.Law J}
    {x : I → Query W} {y : J → Query W} {D : ℝ}
    (hcover : Covers pinLaw y μ x D) (q : Probe.Law W) (T : ℕ)
    (hT : 0<T) (hD : 0<D) :
    scan pinLaw y (fun p => reportDrift K ν hC hν hK p μ x) T q/(T:ℝ) ≤
      C*√(√(D/(T:ℝ))) := by
  have hT' : (0:ℝ)<T := by exact_mod_cast hT
  let e := √(√(D/(T:ℝ)))
  have hp : 0<e := sqrt_pos.mpr (sqrt_pos.mpr (div_pos hD hT'))
  have he : e^4=D/(T:ℝ) := by
    rw [show e^4=(e^2)^2 by ring]
    unfold e
    rw [sq_sqrt (sqrt_nonneg _),sq_sqrt (div_nonneg hD.le hT'.le)]
  have he' : D=(T:ℝ)*e^4 := by rw [he,mul_div_cancel₀ _ hT'.ne']
  have hs := report_drift_after_pins K ν hC hν hK hcover q T hp.le
  have H : C*(D+3*T*e^4) = (4*e^3)*(C*e*(T:ℝ)) := by rw [he']; ring
  rw [H] at hs
  apply (div_le_iff₀ hT').mpr
  exact le_of_mul_le_mul_left hs (by positivity)

end Response.ERLower

#print axioms Response.ERLower.paid_report_readout
#print axioms Response.ERLower.report_drift_after_pins
#print axioms Response.ERLower.normalized_report_drift
