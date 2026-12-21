module

public import RegularPruneAverage
public import RegularPruneCut
public import RegularPruneLoss
public import RegularPruningCriterion
public import RegularRootInput
public import Response.Regular.TwinColouring
@[expose] public section

/-! The additional checks needed for the near and middle bounds cost
vanishing planted mass. The cycle restriction is already part of the mark. -/
open Finset Filter Real Equiv Response.ER.Warning
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit.Planted
open Marked Residual

private theorem absolute_to_window {k d n m : ℕ} {p a b : ℝ}
    (g : FixedInput (Fin k) d p) (φ : Fin m × Bool ≃ socket n (d+1))
    (h : q p k ^ m * b ≤ Z p k (d+1) ^ n * a) :
    b ≤ exp (n*Low.rate k (d+1) p) * a := by
  have hp := g.qpos
  rw [Fintype.card_fin] at hp
  apply le_of_mul_le_mul_left _ (pow_pos hp m)
  rw [← mul_assoc,scale_eq g φ]
  exact h

set_option maxHeartbeats 800000 in
theorem pruning {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/1000000) :
    ∀ᶠ k : ℕ in atTop, ∀ u p, Twin.RateWindow k (u+2) p →
      FixedInput (Fin k) (u+1) p → Prunable k u p δ := by
  have hδ : δ ≤ 0.001 := by linarith
  filter_upwards [rateWindow_degree_close,rateWindow_weightScale,
    Twin.limits 2 hd,local_failures 2 hd hδ,expansion_loss 2 hu,eventually_ge_atTop (6:ℕ)]
    with k degrees scaling centre failures expand hk
  intro u p win g τ pairs ε small hc norm j ρ hρ
  have degree := degrees u p win
  obtain ⟨hp,scale⟩ := scaling u p win g
  have top : admissible (u+2) ≤ atTop := inf_le_left
  have light := singleTilt_valid_light g hp scale top small
  obtain ⟨S⟩ := Twin.settings (show 0 < k by omega) (u+1) j hd hρ
  obtain ⟨η₀,h₀,changes⟩ := expand (u+1) p degree win.1 S.α S.ap
  obtain ⟨η,hη,le,margin⟩ := Twin.shrink_slack hd h₀ j
  have sm := margin η le_rfl
  have he : exp η-1 ≤ δ/2 :=
    sm.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have one : η ≤ 1 := by linarith only [add_one_le_exp η,hδ,he]
  have reg := regular_window g τ ε norm hη
  refine ⟨prune τ S,?_,mixed_survivors g (centre _ _ degree win.1) hδ sm τ ε S reg⟩
  apply loss_of_bound τ pairs ε S hc norm
    (reg.mono fun _ h _ hx => (h _ (mem_filter.mp hx).2).live)
  intro c hpos
  filter_upwards [reg,light,changes.filter_mono top,
    (failures _ _ degree win.1 g η he S c hpos).filter_mono top] with n ok wt ex loc
  intro m φ X
  have R (x) (hx : x ∈ X) := ok x (mem_filter.mp hx).2
  have L (x) (hx : x ∈ X) := (wt x (mem_filter.mp hx).2).2
  refine (loc m φ X R L).trans (add_le_add le_rfl ?_)
  apply absolute_to_window g φ
  have e := ex φ X (Twin.radius S.α n) (Fintype.card_fin n) (Nat.le_ceil _) (by
    intro x hx
    have P := R x hx
    refine ⟨P.live,⟨P.ports,P.port_type φ,fun a => ?_⟩,?_⟩
    · exact (P.upper a).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr le)
        (mul_nonneg (g.letter _).le (g.letter _).le))
    · have low : ∀ a, 2/5 ≤ Fintype.card (Fin k) * plantedLetter (Fin k) p a :=
        letter_lower (by rw [Fintype.card_fin]; exact_mod_cast hk)
          (by simpa only [Fintype.card_fin] using win.1)
      simpa only [Fintype.card_fin] using P.large one low φ)
  rw [Fintype.card_fin] at e
  exact e

#print axioms pruning
end Response.Regular.PairingLimit.Planted
