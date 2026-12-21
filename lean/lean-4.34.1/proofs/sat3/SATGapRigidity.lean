module

public import Response.SAT.Prior
@[expose] public section

/-! The exact Gram gap separates calibrated channels with a nontrivial regular prior. -/

noncomputable section
namespace Response.SAT
open Finset MeasureTheory

variable {ρ : ER.Law} {μ ν : ChannelLaw}

private theorem drift_nonnegative (hm : Calibrated ρ μ)
    (hρ : 0 < ∫ x, x.val * x.val ∂ρ.toMeasure) (i : ℕ × ℕ) :
    0 ≤ drift μ ν i := by
  have hp := paired_moment hm hρ (i.1+2) i.2
  unfold drift
  positivity

theorem drift_le_gap (hr : Regular ρ) (hm : Calibrated ρ μ) (hn : Calibrated ρ ν)
    (hρ : 0 < ∫ x, x.val * x.val ∂ρ.toMeasure) (i : ℕ × ℕ) :
    drift μ ν i ≤ gap μ ν := by
  have hs := gram (hm.interior hr) (hn.interior hr) hm hn
  simpa only [sum_singleton] using
    sum_le_hasSum {i} (fun j _ => drift_nonnegative hm hρ j) hs

theorem calibrated_gap_nonneg (hr : Regular ρ) (hm : Calibrated ρ μ) (hn : Calibrated ρ ν)
    (hρ : 0 < ∫ x, x.val * x.val ∂ρ.toMeasure) : 0 ≤ gap μ ν :=
  (drift_nonnegative hm hρ (0, 0)).trans (drift_le_gap hr hm hn hρ (0, 0))

/-- Every higher mixed moment agrees if the gap vanishes. Calibration
supplies the two lower orders, so moment uniqueness gives equality of laws. -/
theorem calibrated_gap_eq_zero_iff (hr : Regular ρ) (hm : Calibrated ρ μ) (hn : Calibrated ρ ν)
    (hρ : 0 < ∫ x, x.val * x.val ∂ρ.toMeasure) : gap μ ν = 0 ↔ μ = ν := by
  constructor
  · intro hg
    apply mixed_ext
    intro s t
    have hc : Continuous (fun x : ER.UnitInterval => x.val ^ t) := by fun_prop
    match s with
    | 0 => simpa [mixed, mono] using (hm _ hc).1.trans (hn _ hc).1.symm
    | 1 => simpa [mixed, mono] using (hm _ hc).2.trans (hn _ hc).2.symm
    | a+2 =>
      have hd := drift_le_gap hr hm hn hρ (a,t)
      rw [hg] at hd
      by_contra he
      have hp := paired_moment hm hρ (a+2) t
      exact (not_lt_of_ge hd) (div_pos
        (mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm he)))) (by dsimp; positivity))
  · rintro rfl
    simp [gap]

theorem calibrated_gap_pos (hr : Regular ρ) (hm : Calibrated ρ μ) (hn : Calibrated ρ ν)
    (hρ : 0 < ∫ x, x.val * x.val ∂ρ.toMeasure) (h : μ ≠ ν) : 0 < gap μ ν :=
  lt_of_le_of_ne (calibrated_gap_nonneg hr hm hn hρ) fun hz =>
    h ((calibrated_gap_eq_zero_iff hr hm hn hρ).mp hz.symm)

end Response.SAT
