module

public import ERReportWindow
public import ERReportStability
public import Response.ERLower.OfferCap
@[expose] public section

/-! Carry a pre/post pair of empirical reports under the true emitted
offer, not under reference-uniform locations. -/
open scoped Classical BigOperators
open Finset MeasureTheory Real
open Response.ER Response.ER.Probe Response.ER.Pins Response.SATGraph
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A I S L W U V O : Type} {rev : A → A} {h : ℕ}
  [Fintype A] [Fintype I] [Fintype S] [Fintype L] [Fintype W] [Fintype U] [Fintype V] [Fintype O]
  [Nonempty A] [Nonempty I] [Nonempty S]
  (M : SingleWindowData rev I S L W U V h) (p : Probe.Law A)
  {ρ p₀ : ℝ} (near : M.RelativeStock p ρ)
  (hρ : 0 ≤ ρ) (h₀ : 0 < p₀) (hp₀ : ∀ a, p₀ ≤ p.w a)

private theorem centered_diff (q q' : Probe.Law W) (i : I) (a : A) :
    |M.entry p near hρ h₀ hp₀ q i a - M.entry p near hρ h₀ hp₀ q' i a| ≤
      |prob q (M.window.table.tests M.words (i,a)) -
        prob q' (M.window.table.tests M.words (i,a))| + 2 * (ρ/(ρ+p₀)) := by
  let α := M.entry p near hρ h₀ hp₀ q i a
  let β := M.entry p near hρ h₀ hp₀ q' i a
  let x := prob q (M.window.table.tests M.words (i,a))
  let y := prob q' (M.window.table.tests M.words (i,a))
  have e₁ : |α - x| ≤ ρ / (ρ + p₀) := abs_sub_comm x α ▸ M.centered_entry p near hρ h₀ hp₀ q i a
  have e₂ : |y - β| ≤ ρ / (ρ + p₀) := M.centered_entry p near hρ h₀ hp₀ q' i a
  have e₃ := abs_sub_le α x β
  have e₄ := abs_sub_le x y β
  change |α - β| ≤ |x - y| + _
  linarith only [e₁,e₂,e₃,e₄]

variable (K : W → Probe.Law O) (ν : Probe.Law O) {C : ℝ}
    (hC : 0 < C) (hν : ∀ o, 0 < ν.w o) (hK : ∀ o w, (K w).w o ≤ ν.w o * C)

def paidMoment (j : A →₀ ℕ) (q : Probe.Law W) : ℝ :=
  avg (mix q K) (fun o =>
    |momentRead j (physicalChannel M p near hρ h₀ hp₀ q) -
      momentRead j (physicalChannel M p near hρ h₀ hp₀ (after q (relativeQuery K ν hC hν hK o)))|)

/-- Left side is already averaged under the actual emitted locations;
only a single same-pool coordinate drift is charged. -/
theorem paidMoment_bound (j : A →₀ ℕ) (q : Probe.Law W) :
    paidMoment M p near hρ h₀ hp₀ K ν hC hν hK j q ≤
      testSize j * ((∑ a, reportDrift K ν hC hν hK q (uniform I)
        (fun i => M.window.table.tests M.words (i,a))) + Fintype.card A * (2 * (ρ/(ρ+p₀)))) := by
  unfold paidMoment
  have e (o : O) :
      |momentRead j (physicalChannel M p near hρ h₀ hp₀ q) -
        momentRead j (physicalChannel M p near hρ h₀ hp₀ (after q (relativeQuery K ν hC hν hK o)))| ≤
        testSize j * avg (uniform I) (fun i => ∑ a, |M.entry p near hρ h₀ hp₀ q i a -
          M.entry p near hρ h₀ hp₀ (after q (relativeQuery K ν hC hν hK o)) i a|) :=
    momentRead_centered_drift _ _ _
  refine (Probe.mono (mix q K) e).trans ?_
  rw [Probe.scale]
  apply mul_le_mul_of_nonneg_left _ (testSize_pos j).le
  have h (o : O) : avg (uniform I) (fun i => ∑ a, |M.entry p near hρ h₀ hp₀ q i a -
        M.entry p near hρ h₀ hp₀ (after q (relativeQuery K ν hC hν hK o)) i a|) ≤
      (∑ a, avg (uniform I) (fun i =>
        |prob (after q (relativeQuery K ν hC hν hK o)) (M.window.table.tests M.words (i,a)) -
          prob q (M.window.table.tests M.words (i,a))|)) + Fintype.card A * (2 * (ρ/(ρ+p₀))) := by
    rw [← Probe.avg_sum]
    conv_rhs => rw [← Probe.avg_const (uniform I) (Fintype.card A * (2 * (ρ/(ρ+p₀)))), ← Probe.add]
    apply Probe.mono
    intro i
    simpa only [abs_sub_comm, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := univ) (fun a _ => centered_diff M p near hρ h₀ hp₀ q
        (after q (relativeQuery K ν hC hν hK o)) i a))
  refine (Probe.mono (mix q K) h).trans_eq ?_
  simp only [Probe.add, Probe.avg_sum, avg_const, reportDrift]

theorem normalized_paidMoment_bound (j : A →₀ ℕ) (T : ℕ) (hT : 0 < T) :
    scan (uniform (S × A)) M.window.query (paidMoment M p near hρ h₀ hp₀ K ν hC hν hK j)
      T M.base / (T : ℝ) ≤ testSize j *
      (Fintype.card A * (C * Real.sqrt (Real.sqrt
        (((Fintype.card (S × A) : ℝ) / Fintype.card I) / T))) +
       Fintype.card A * (2 * (ρ / (ρ + p₀)))) := by
  let D : ℝ := (Fintype.card (S × A) : ℝ) / Fintype.card I
  let U (a : A) (q : Probe.Law W) :=
    reportDrift K ν hC hν hK q (uniform I) (fun i => M.window.table.tests M.words (i,a))
  let b : ℝ := Fintype.card A * (2 * (ρ / (ρ + p₀)))
  have hD : 0 < D := by unfold D; positivity
  have hT' : 0 < (T : ℝ) := by exact_mod_cast hT
  have hscan (s : Finset A) :
      scan (uniform (S × A)) M.window.query (fun q => ∑ a ∈ s, U a q) T M.base =
        ∑ a ∈ s, scan (uniform (S × A)) M.window.query (U a) T M.base := by
    induction s using Finset.induction_on with
    | empty => simp only [sum_empty, scan_const, mul_zero]
    | @insert a s ha ih => simp only [sum_insert ha, scan_add, ih]
  have hh (a : A) :
      scan (uniform (S × A)) M.window.query (U a) T M.base / (T : ℝ) ≤
        C * Real.sqrt (Real.sqrt (D / T)) :=
    normalized_report_drift K ν hC hν hK (M.covered_pins a) M.base T hT hD
  change _ ≤ testSize j * (Fintype.card A * (C * Real.sqrt (Real.sqrt (D / T))) + b)
  have H := scan_mono (uniform (S × A)) M.window.query _ _ T M.base
    (paidMoment_bound M p near hρ h₀ hp₀ K ν hC hν hK j)
  change _ ≤ scan (uniform (S × A)) M.window.query
    (fun q => testSize j * ((∑ a, U a q) + b)) T M.base at H
  rw [scan_scale, scan_add, hscan, scan_const] at H
  refine (div_le_div_of_nonneg_right H hT'.le).trans ?_
  rw [mul_div_assoc, add_div, sum_div, mul_div_cancel_left₀ _ hT'.ne']
  apply mul_le_mul_of_nonneg_left _ (testSize_pos j).le
  rw [← show (∑ _a : A, C * Real.sqrt (Real.sqrt (D / T))) =
      Fintype.card A * (C * Real.sqrt (Real.sqrt (D / T))) by
    simp only [sum_const, card_univ, nsmul_eq_mul]]
  exact add_le_add_left (sum_le_sum (fun a _ => hh a)) b

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.paidMoment_bound
#print axioms Response.ERLower.ReportFixed.normalized_paidMoment_bound
