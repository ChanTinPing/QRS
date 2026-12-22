module

public import Palomar.ER.Statement
import ERThreshold
import Response.ER.Branch

@[expose] public section

open Filter MeasureTheory Real
open Set (Icc Ioo)
open scoped Topology

namespace Palomar.ER

private theorem eval_eq {k : ℕ} (us : List ℝ) (f : State k → ℝ) :
    eval us f = Response.ER.eval us f := by
  induction us generalizing f with
  | nil => rfl
  | cons u us ih =>
    rw [eval, Response.ER.eval, ih]
    rfl

private theorem beta_eq (k : ℕ) (us : List ℝ) :
    beta k us = Response.ER.beta k us := by
  simp only [beta, Response.ER.beta, Z, Response.ER.Z, Y, Response.ER.Y, eval_eq]
  rfl

private theorem phi_eq (k : ℕ) (d : ℝ) (P : Law) :
    phi k d P = Response.ER.phi k d P := by
  have z_eq (us : List ℝ) : Z k us = Response.ER.Z k us := by
    simp only [Z, Response.ER.Z, eval_eq]
    rfl
  simp only [phi, Response.ER.phi, z_eq]
  with_unfolding_all rfl

private theorem threshold_eq (k : ℕ) : threshold k = Response.ER.threshold k := by
  simp only [threshold, Response.ER.threshold, phi_eq]

private theorem score_eq (k : ℕ) (d : ℝ) : score k d = Response.ER.score k d := by
  simp only [score, Response.ER.score, phi_eq]
  with_unfolding_all rfl

private theorem left_eq (k : ℕ) : left k = Response.ER.left k := by
  with_unfolding_all rfl

private theorem right_eq (k : ℕ) : right k = Response.ER.right k := by
  with_unfolding_all rfl

private theorem colorProb_eq (k n : ℕ) (d : ℝ) : colorProb k n d = Response.ER.colorProb k n d := by
  with_unfolding_all rfl

private theorem chance_eq (k n : ℕ) (d : ℝ) : Fixed.chance k n d = Response.ER.Fixed.chance k n d := by
  with_unfolding_all rfl

private theorem coloursBetween_eq (a b n : ℕ) (d : ℝ) :
    coloursBetween a b n d = Response.ER.coloursBetween a b n d := by
  with_unfolding_all rfl

private theorem output_eq {k : ℕ} (hk : 2 ≤ k) (d : ℝ) (P : Law) :
    outputMeasure k d P = Response.ER.outputMeasure hk d P := by
  unfold outputMeasure Response.ER.outputMeasure
  congr 1
  funext j
  have message_eq : @message k j = @Response.ER.message k hk j := by
    funext u
    apply Subtype.ext
    obtain ⟨lo, hi⟩ := Response.ER.beta_mem hk _ (Response.ER.inputs_mem u)
    simp only [message, Response.ER.message, Subtype.coe_mk, beta_eq]
    have input_eq : inputs u = Response.ER.inputs u := rfl
    rw [input_eq, max_eq_right lo, min_eq_right hi]
  rw [message_eq]
  rfl

theorem variational_branch {k : ℕ} {d : ℝ} (hk : 10000 ≤ k) (hl : 128 ≤ log k)
    (hd : d ∈ Icc (left k) (right k)) :
    ∃ _ : 0 < d, ∃ hnorm : ∀ Q : Law, IsProbabilityMeasure (outputMeasure k d Q), ∃ P : Law,
      (∀ Q : Law, (wild Q ≤ 1/((k:ℝ)-1) ∧ Q = transform k d hnorm Q) ↔ Q = P) ∧
      Tendsto (fun n : ℕ => (transform k d hnorm)^[n] hard) atTop (𝓝 P) ∧
      score k d = phi k d P ∧ IsLeast (Set.range (phi k d)) (min 0 (score k d)) := by
  have hk' : 2 ≤ k := by omega
  obtain ⟨hd', P, fixed, iterate, scoreEq, least⟩ :=
    Response.ER.variational_branch hk hl hd
  have hnorm : ∀ Q : Law, IsProbabilityMeasure (outputMeasure k d Q) := by
    intro Q
    rw [output_eq hk']
    exact Response.ER.output_prob hk' hd'.le Q
  have transform_eq : transform k d hnorm = Response.ER.transform hk' hd'.le := by
    funext Q
    exact Subtype.ext (output_eq hk' d Q)
  refine ⟨hd', hnorm, P, ?_, ?_, ?_, ?_⟩
  · rw [transform_eq]
    exact fixed
  · rw [transform_eq]
    exact iterate
  · simpa only [score_eq, phi_eq] using scoreEq
  · rw [show phi k d = Response.ER.phi k d from funext (phi_eq k d), score_eq]
    exact least

theorem variational_zero {k : ℕ} (hk : 10000 ≤ k) (hl : 128 ≤ log k) :
    threshold k ∈ Ioo (left k) (right k) ∧ score k (threshold k) = 0 ∧
      ∀ x ∈ Icc (left k) (right k), score k x = 0 → x = threshold k := by
  simpa only [threshold_eq, score_eq, left_eq, right_eq] using Response.ER.variational_zero hk hl

theorem er_threshold_location :
    largeColourThreshold ∧ (∀ᶠ k : ℕ in atTop, fixedSides k) ∧
      (∀ᶠ d : ℝ in atTop, ∃ k, location d k) := by
  simpa only [largeColourThreshold, Response.ER.largeColourThreshold, strictSides,
    Response.ER.strictSides, fixedSides, Response.ER.fixedSides, location, Response.ER.location,
    threshold_eq, colorProb_eq, chance_eq, coloursBetween_eq] using
    Response.ERLower.WordKernel.er_threshold_location

end Palomar.ER
