module

public import ERResidualContinuity
public import ERReportPaidPair
@[expose] public section

/-! Control the uncentered channel itself under an actually emitted
offer. This version needs no stock band or positive stock floor. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool ReportFixed MeasureTheory
open scoped Classical Topology BoundedContinuousFunction

variable {A : Type} [Fintype A]
local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩
open Response.ER.Pins
variable {I S L W U V O : Type} {rev : A → A} {h : ℕ}
  [Fintype I] [Fintype S] [Fintype L] [Fintype W] [Fintype U] [Fintype V] [Fintype O]
  [Nonempty A] [Nonempty I] [Nonempty S]
  (M : SingleWindowData rev I S L W U V h)
  (K : W → Probe.Law O) (ν : Probe.Law O) {C : ℝ}
  (hC : 0 < C) (hν : ∀ o, 0 < ν.w o) (hK : ∀ o w, (K w).w o ≤ ν.w o * C)

def move (j : A →₀ ℕ) (q : Probe.Law W) :=
  avg (mix q K) fun o =>
    |momentRead j (uncentered M q) -
      momentRead j (uncentered M (after q (relativeQuery K ν hC hν hK o)))|

theorem move_le (j : A →₀ ℕ) (q : Probe.Law W) :
    move M K ν hC hν hK j q ≤ testSize j * ∑ a,
      reportDrift K ν hC hν hK q (uniform I) (fun i => M.window.table.tests M.words (i,a)) := by
  unfold move reportDrift
  rw [←Probe.avg_sum,←Probe.scale]
  apply Probe.mono
  intro o
  rw [uncentered_moment,uncentered_moment,empiricalRootRead,empiricalRootRead,
    abs_sub_comm,←Probe.avg_sum,←Probe.scale]
  refine (abs_avg_sub _ _ _).trans ?_
  apply Probe.mono
  intro i
  refine (clippedMonomial_variation j _ _).trans_eq ?_
  simp only [SingleWindowData.empirical_entry]

theorem move_scan (j : A →₀ ℕ) (T : ℕ) (hT : 0 < T) :
    scan (uniform (S × A)) M.window.query (move M K ν hC hν hK j) T M.base / (T:ℝ) ≤
    testSize j * (Fintype.card A * (C * Real.sqrt (Real.sqrt
      (((Fintype.card (S × A) : ℝ) / Fintype.card I) / T)))) := by
  let D : ℝ := (Fintype.card (S × A) : ℝ) / Fintype.card I
  let v (a : A) (q : Probe.Law W) := reportDrift K ν hC hν hK q (uniform I)
    (fun i => M.window.table.tests M.words (i,a))
  have hscan (s : Finset A) :
      scan (uniform (S × A)) M.window.query (fun q => ∑ a ∈ s, v a q) T M.base =
        ∑ a ∈ s, scan (uniform (S × A)) M.window.query (v a) T M.base := by
    induction s using Finset.induction_on with
    | empty => simp only [sum_empty,scan_const,mul_zero]
    | @insert a s ha ih => simp only [sum_insert ha,scan_add,ih]
  have h := scan_mono (uniform (S × A)) M.window.query _ _ T M.base (move_le M K ν hC hν hK j)
  change _ ≤ scan _ _ (fun q => testSize j * ∑ a, v a q) T M.base at h
  rw [scan_scale,hscan] at h
  refine (div_le_div_of_nonneg_right h (Nat.cast_nonneg T)).trans ?_
  rw [mul_div_assoc,sum_div]
  apply mul_le_mul_of_nonneg_left _ (testSize_pos j).le
  have e (a : A) :
      scan (uniform (S × A)) M.window.query (v a) T M.base / (T:ℝ) ≤
        C * Real.sqrt (Real.sqrt (D / T)) :=
    normalized_report_drift K ν hC hν hK (M.covered_pins a) M.base T hT (by positivity)
  exact (sum_le_sum fun a _ => e a).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul])

def paidCoupling (T : ℕ) [NeZero T] : ProbabilityMeasure (Channel A × Channel A) :=
  let Q := stacked (pinHistory M T) (fun a => mix (pinBelief M a) K)
  let Y := fun a : Σ _ : ActualPins T S A, O =>
    (uncentered M (pinBelief M a.1),
      uncentered M (after (pinBelief M a.1) (relativeQuery K ν hC hν hK a.2)))
  ⟨atoms Q Y,atoms_probability _ _⟩

omit [Fintype L] in
theorem coupling_read (T : ℕ) [NeZero T] (f : Channel A × Channel A → ℝ) :
    (∫ x, f x ∂(paidCoupling M K ν hC hν hK T).val) =
      avg (pinHistory M T) fun a => avg (mix (pinBelief M a) K) fun o =>
        f (uncentered M (pinBelief M a),
          uncentered M (after (pinBelief M a) (relativeQuery K ν hC hν hK o))) := by
  rw [paidCoupling,atoms_read,avg_stacked]

theorem coupling_bound (j : A →₀ ℕ) (T : ℕ) [NeZero T] :
    (∫ x, |momentRead j x.1 - momentRead j x.2| ∂(paidCoupling M K ν hC hν hK T).val) ≤
      testSize j * (Fintype.card A * (C * Real.sqrt (Real.sqrt
        (((Fintype.card (S × A) : ℝ) / Fintype.card I) / T)))) := by
  apply le_trans _ (move_scan M K ν hC hν hK j T (NeZero.pos _))
  rw [coupling_read,pinHistory,avg_stacked]
  let F := move M K ν hC hν hK j
  change avg (uniform (Fin T)) (fun t =>
    informed M.base (pins (uniform (S × A)) M.window.query t.val) F) ≤ _
  rw [←scan_transcripts,div_eq_inv_mul]
  simp only [avg,Probe.uniform,Fintype.card_fin,←mul_sum]
  exact le_of_eq (congrArg (fun u => (T:ℝ)⁻¹ * u) (Fin.sum_univ_eq_sum_range (fun t : ℕ =>
    informed M.base (pins (uniform (S × A)) M.window.query t) F) T))

#print axioms coupling_bound
#print axioms move_scan
end Response.ERLower.Macro
