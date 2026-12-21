module

public import Response.Regular.RepairTape
@[expose] public section

open Finset Equiv Real Filter Topology Response.ER.Profile Response.Regular.SelfClass Response.Regular.Repair
open scoped Classical
noncomputable section
namespace Response.Regular.Residual

theorem forest_lower (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, ∀ p : ℝ, |(n:ℝ)-2*k*log k| ≤ C*log k →
      p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) →
      ∀ g : FixedInput (Fin k) n p, ∀ η, η ≤ 1 →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        (P : StarProfile V E g η) (φ : E × Bool ≃ V × Fin (n+1)), Fintype.card V = N →
        c * testedMean φ (typeSet V P.t) (fun _ _ _ => True) ≤
          testedMean φ (typeSet V P.t) (fun σ m _ =>
            ∀ v, ¬ (groupedNet φ σ).exposed m v) := by
  filter_upwards [weight_scales C,repair_scales C] with k w r
  intro n p win input g η small
  have eq := g.equation
  rw [Fintype.card_fin] at eq
  obtain ⟨hp,scale⟩ := w n p win ⟨input,eq⟩
  have s := (r n p win ⟨input,eq⟩).2
  have z := multiplier_pos g η
  refine ⟨(multiplier k n p η)⁻¹,inv_pos.mpr z,?_⟩
  have f := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const (floor_pos g η)
  filter_upwards [f.eventually (eventually_ge_atTop (2+16*((n:ℝ)+1)*budget k n)),
    eventually_gt_atTop (0:ℕ)] with N large pos
  intro V E _ _ _ _ P φ card
  subst N
  rw [disintegrate φ _ (fun x h => P.live h),disintegrate φ _ (fun x h => P.live h),
    ← mul_div_assoc,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x hx => ?_) (by positivity)
  simp only [filter_true]
  refine le_trans ((inv_mul_le_iff₀ z).mpr (repair P hx φ pos small hp scale s large)) ?_
  apply Nat.cast_le.mpr
  apply card_le_card
  intro σ h
  obtain ⟨a,b⟩ := mem_filter.mp h
  simp only [mem_filter]
  refine ⟨a,fun v hv => ?_⟩
  have e := has_cycle (active_iff (P.live hx) (mem_filter.mp a).2) hv
  exact e.ne_empty b

end Response.Regular.Residual
