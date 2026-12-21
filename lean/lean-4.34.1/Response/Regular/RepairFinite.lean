module

public import Response.Regular.RepairStep
@[expose] public section

open Finset Response.Regular.SelfClass
open scoped Classical
noncomputable section
namespace Response.Regular.Repair

variable {W V Ω : Type} [DecidableEq W] [Fintype V] {U : Finset W} {t : Finset Ω}
    {r : Ω → W → W} (D : SelfClass U t r) (src : W → V) (R : W → W → Prop)

def factor (d : ℕ) (μ : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | K+1, B => 1 + ((d:ℝ)^2*(B+4)/μ)*factor d μ K (B+4)

theorem factor_pos (d K : ℕ) {μ B : ℝ} (p : 0 < μ) (b : 0 ≤ B) :
    0 < factor d μ K B := by
  induction K generalizing B with
  | zero => exact one_pos
  | succ K ih =>
    rw [factor]
    have t := ih (B:=B+4) (by positivity)
    positivity

include D in
theorem finite (app : Applicable src R) {d : ℕ} (deg : ∀ v, (sockets src U v).card ≤ d)
    {μ B : ℝ} (pos : 0 < μ) (N : 0 < Fintype.card V) (K : ℕ) (b : 0 ≤ B) :
    ((good src R U t r d K μ B).card:ℝ) ≤
      factor d μ K B * (forests src R U t r).card := by
  induction K generalizing B with
  | zero =>
    rw [factor,one_mul]
    refine Nat.cast_le.mpr (card_le_card fun ω h => ?_)
    obtain ⟨a,z,_⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨a,card_eq_zero.mp (Nat.eq_zero_of_le_zero z)⟩
  | succ K ih =>
    rw [factor,add_mul,one_mul,mul_assoc]
    exact (step D src R app deg pos N).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (ih (B:=B+4) (by positivity)) (by positivity)))

end Response.Regular.Repair
