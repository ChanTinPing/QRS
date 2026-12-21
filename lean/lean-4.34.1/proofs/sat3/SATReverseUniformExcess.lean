module

public import SATReverseExcessBound
@[expose] public section

noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Response.SATModel.CensusReturn Filter Set
namespace Response.SATModel.ReverseReport

variable {d m n : ℕ} {Γ : SignedReports d}

theorem bit_tolerance {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ δ ≤ ε ∧ ∀ s,2*δ < baseFactor * (spanFactor s * ε) := by
  let f := fun s=> baseFactor * (spanFactor s * ε)
  have hp (s : Bool) : 0 < f s := pos_of_ne_zero
    (mul_ne_zero baseFactor_ne (mul_ne_zero (spanFactor_ne s) hε.ne'))
  obtain ⟨a,ha,hu⟩ := exists_between (lt_min (hp false) (hp true))
  let δ := min ε (a/2)
  refine ⟨δ,lt_min hε (ENNReal.div_pos ha.ne' (by norm_num)),min_le_left _ _,fun s=>?_⟩
  have hb : 2*δ ≤ a := by
    rw [two_mul]
    exact (add_le_add (min_le_right _ _) (min_le_right _ _)).trans_eq (ENNReal.add_halves _)
  cases s
  · exact hb.trans_lt (lt_of_lt_of_le hu (min_le_left _ _))
  · exact hb.trans_lt (lt_of_lt_of_le hu (min_le_right _ _))

theorem CountableFixed.small_errors {ε : ℝ≥0∞} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∀ (Δ : SignedReports n) (h : CountableFixed n Δ),
      ∃ K : HalfReader n, BitBlind K ∧ ∀ s,
        payAt (h.reply s) (canonical K s) ≤ ε ∧ stepError K s ≤ ε := by
  obtain ⟨δ,hδ,he,hs⟩ := bit_tolerance hε
  filter_upwards [CountableFixed.paired_canonical hδ] with n hn Δ h
  obtain ⟨E⟩ := h.has_reader
  obtain ⟨K,hK,hp⟩ := hn Δ h E
  refine ⟨K,hK,fun s=>⟨(hp s).1.trans he,?_⟩⟩
  by_contra! hlt
  exact (hs s).not_ge ((mul_le_mul_right (mul_le_mul_right hlt.le _) _).trans
    ((E.stepError_bound K s).trans (mul_le_mul_right (hp s).2 _)))

#print axioms CountableFixed.small_errors
end Response.SATModel.ReverseReport
