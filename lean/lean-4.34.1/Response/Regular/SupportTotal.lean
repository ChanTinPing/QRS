module

public import Response.Regular.WitnessSum
public import Response.Regular.SupportSubsets
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace Response.Regular
variable {V : Type} [DecidableEq V]

def lightCentres (V C : Type) [Fintype V] [Fintype C] [DecidableEq C]
    (d : ℕ) (w M : ℝ) := univ.filter fun a : V → C => ∀ i, 2 * w * d^2 * colourSize a i ≤ M

def supportWeight (V C : Type) [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (d : ℕ) (B w M : ℝ) :=
  B^Fintype.card V * ∑ a ∈ lightCentres V C d w M,
    ∑ b : V → C, ∑ s ∈ coveredProposals a b d, w^s.card

theorem support_weight (V C : Type) [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (d : ℕ) {B w M : ℝ} (hb : 0 ≤ B) (hw : 0 < w) :
    supportWeight V C d B w M ≤
      (B * Fintype.card C * exp (1 + M) * (2 * w * d^2))^Fintype.card V *
        (Fintype.card V:ℝ)^Fintype.card V := by
  let A := lightCentres V C d w M
  have size : (A.card:ℝ) ≤ (Fintype.card C:ℝ)^Fintype.card V := by
    have h := card_le_univ A
    rw [Fintype.card_fun] at h
    exact_mod_cast h
  unfold supportWeight
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s:=A) (fun a ha =>
    witness_sum a hw (mem_filter.mp ha).2)) (pow_nonneg hb _)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right size (by positivity))
    (by positivity)).trans_eq ?_
  rw [← mul_pow, ← mul_pow, ← mul_pow]
  ring

theorem support_total (u : Finset V) (C : Type) [Fintype C] [DecidableEq C]
    (s d : ℕ) {B w M : ℝ} (hb : 0 ≤ B) (hw : 0 < w) :
    (∑ U ∈ u.powersetCard s, supportWeight (↥U) C d B w M) ≤
      (B * Fintype.card C * exp (1 + M) * (2 * w * d^2) * (exp 1 * u.card))^s := by
  let z := B * Fintype.card C * exp (1 + M) * (2 * w * d^2)
  refine (sum_le_sum (s:=u.powersetCard s)
    (g:=fun _ => z^s * (s:ℝ)^s) ?_).trans ?_
  · intro U hU
    simpa only [Fintype.card_coe,(mem_powersetCard.mp hU).2,z] using
      support_weight (↥U) C d (M:=M) hb hw
  · rw [sum_const,nsmul_eq_mul,mul_left_comm,show B * Fintype.card C * exp (1 + M) * (2 * w * d^2) = z from rfl,mul_pow z]
    exact mul_le_mul_of_nonneg_left (support_subsets u s) (by unfold z; positivity)

end Response.Regular
