module

public import FVTerminalOverlap
@[expose] public section

/-!
# Terminal scales in the finite-variance chain

The constants use only the smaller of the two truncated first moments.
The same split into binary classes gives a uniform fixed-volume estimate
on every atomless law, without any tail or centering requirement.
-/

namespace FVTerminal
noncomputable section
open SpinChain ChainOrder FiniteField MeasureTheory Real Filter

private theorem isolate {a β σ M R : ℝ} (ha : 0 < a) (hb : 0 < β) (hM : 0 < M)
    (h : min 1 (β * a^(-σ)) * M * (a^2 * R) ≤ 36 * a * √a) :
    R ≤ 36 / M * (a^(-(1/2:ℝ)) + β⁻¹ * a^(σ-1/2)) := by
  let t := β * a^(-σ)
  have ht : 0 < t := by unfold t; positivity
  have h₁ : 1 ≤ min 1 t * (1 + t⁻¹) := by
    rcases le_total 1 t with h' | h'
    · rw [min_eq_left h', one_mul]
      exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right h', mul_add, mul_inv_cancel₀ ht.ne', mul_one]
      linarith
  have he : a^(-(1/2:ℝ)) + β⁻¹ * a^(σ-1/2) = (1+t⁻¹)/√a := by
    unfold t
    rw [rpow_neg ha.le, rpow_sub ha, ← sqrt_eq_rpow, rpow_neg ha.le,
      mul_inv_rev, inv_inv]
    ring
  rw [he]
  apply le_of_mul_le_mul_left _ (show 0 < min 1 t * M * a^2 by positivity)
  rw [mul_assoc (min 1 t * M)]
  refine h.trans ?_
  have hl := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 36 * a * √a by positivity)
  rw [mul_one] at hl
  refine hl.trans_eq ?_
  field_simp
  rw [sq_sqrt ha.le]

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem terminal_sq (hm : 0 < mass ν) {L s n : ℕ} {β σ : ℝ} (hn : 0 < n)
    (h : s+n ≤ L) (hb : 0 < β) (hσ : 0 ≤ σ) (per : Bool) (p : Spin L → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp' : ∑ x, p x ≠ 0) :
    1 - (∫ g, pair (Covariance.law p (energy per σ g) β)
      (fun w => meanOn (site w) s n ^ 2) ∂Measure.pi (fun _ : Edge L => ν)) ≤
      36 / mass ν * ((n:ℝ)^(-(1/2:ℝ)) + β⁻¹ * (n:ℝ)^(σ-1/2)) :=
  isolate (by positivity) hb hm (aggregated (per := per) hp hp' h hn hb hσ hm.le)

theorem terminal (ν : Measure ℝ) [IsProbabilityMeasure ν] (hi : Integrable id ν)
    (hm : (∫ x, x ∂ν) = 0) (hv : 0 < ∫ x, x^2 ∂ν) :
    ∃ C : ℝ, 0 < C ∧ Terminal ν C := by
  have hmass := mass_pos hi hm hv
  refine ⟨36/mass ν, by positivity, ?_⟩
  intro L s n β σ hn h hb hσ per p hp hp'
  exact (sub_le_sub_left (sq_le_abs (ν := ν) (per := per) (β := β) (σ := σ)
    hp hp' h hn) 1).trans (terminal_sq hmass hn h hb hσ per p hp hp')

theorem atomless (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    Atomless ν := by
  intro σ hσ L hL ε he
  have ht := (kernel_limit ν).eventually (gt_mem_nhds
    (show 0 < (ε/2)^2 by positivity))
  obtain ⟨t, ht, hk⟩ := ((eventually_ge_atTop (0 : ℝ)).and ht).exists
  have hpos : 0 < (L:ℝ)^(-σ) := by positivity
  refine ⟨max 1 (t / (L:ℝ)^(-σ)), ?_⟩
  intro β hβ per p hp hp'
  obtain ⟨hb, hh⟩ := max_le_iff.mp hβ
  exact fixed (per := per) hp hp' (by omega : 0+L ≤ L) hL (by linarith : 0 < β) hσ
    ht ((div_le_iff₀ hpos).mp hh) he.le hk.le

end
end FVTerminal
