module

public import CodegreeMomentAssembly
public import PriorityClockLaw
public import RemovalProcess
@[expose] public section

namespace JSP960.RemovalTerminalLaw

open TerminalInvariants RemovalProcess CodegreeMomentAssembly PriorityClockLaw
open MeasureTheory
open scoped BigOperators ENNReal

variable {I : Type*} [Fintype I]

/-- A uniform ordering is a finite sample point. Keeping the ranking rather
    than collapsing equal output graphs preserves their multiplicities. -/
noncomputable def rankOutcomeLaw {n : ℕ} (e : Fin n ≃ I) : OutcomeLaw (Fin n ≃ I) := by
  classical
  exact {
    outcomes := Finset.univ
    weight := fun _ => (n.factorial : ℝ)⁻¹
    weight_nonneg := fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
    total := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_equiv e, Fintype.card_fin,
        nsmul_eq_mul, mul_inv_cancel₀]
      exact_mod_cast (Nat.factorial_ne_zero n)
  }

/-- Feed the scanned priority order to any terminal graph observable. -/
def terminalGraph {n : ℕ} (g : Graph) (label : I → Offer) (r : Fin n ≃ I) : Graph :=
  (scan g (List.ofFn (fun j => label (r j)))).1

omit [Fintype I] in
theorem terminalGraph_runs {n : ℕ} (g : Graph) (label : I → Offer) (r : Fin n ≃ I) :
    Runs g (terminalGraph g label r) :=
  scan_runs _ _

/-- A finite OutcomeLaw event agrees exactly with its continuous clock
    event, after converting the measure to a real probability. -/
theorem outcome_prob_eq_clock {n : ℕ} (e : Fin n ≃ I) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (P : (Fin n ≃ I) → Bool) :
    prob (rankOutcomeLaw e) P =
      (clockMeasure μ (rankingEvent ((rankOutcomeLaw e).outcomes.filter fun r => P r = true))).toReal := by
  classical
  rw [measure_rankingEvent, ENNReal.toReal_mul, ENNReal.toReal_inv]
  simp only [ENNReal.toReal_natCast]
  unfold prob
  change (∑ r ∈ Finset.univ, (n.factorial : ℝ)⁻¹ * bit (P r)) =
    ((Finset.univ.filter fun r => P r = true).card : ℝ) * (n.factorial : ℝ)⁻¹
  rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  exact Finset.sum_congr rfl fun r _ => by cases P r <;> simp [bit]


omit [Fintype I] in
theorem terminalGraph_isTerminal {n : ℕ} (g : Graph) (hg : g.Nodup)
    (hc : Canonical g) (label : I → Offer) (hcover : ∀ t, Eligible g t → ∃ i, label i = t)
    (r : Fin n ≃ I) : IsTerminal (terminalGraph g label r) := by
  apply complete_scan_is_terminal _ g hg hc
  intro t ht
  obtain ⟨i, hi⟩ := hcover t ht
  exact List.mem_ofFn.mpr ⟨r.symm i, by simpa using hi⟩

/-- All prescribed edges are present in the scanned terminal graph. The
    same definition can receive one book or the union of two books. -/
def targetHit {n : ℕ} (g : Graph) (label : I → Offer) (target : List Edge) (r : Fin n ≃ I) : Bool :=
  target.all fun edge => decide (edge ∈ terminalGraph g label r)

omit [Fintype I] in
theorem targetHit_iff {n : ℕ} (g : Graph) (label : I → Offer) (target : List Edge)
    (r : Fin n ≃ I) :
    targetHit g label target r = true ↔ ∀ edge ∈ target, edge ∈ terminalGraph g label r := by
  simp [targetHit]

theorem target_prob_eq_clock {n : ℕ} (e : Fin n ≃ I) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (g : Graph) (label : I → Offer) (target : List Edge) :
    prob (rankOutcomeLaw e) (targetHit g label target) =
      (clockMeasure μ
        (rankingEvent ((rankOutcomeLaw e).outcomes.filter (fun r => targetHit g label target r = true)))).toReal :=
  outcome_prob_eq_clock e μ (targetHit g label target)

end JSP960.RemovalTerminalLaw
