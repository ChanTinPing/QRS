module

public import Response.Regular.TwinFraction
public import Response.Regular.TwinColouring
@[expose] public section

open Finset Real Filter Topology Equiv
open scoped Classical
noncomputable section
namespace Response.Regular.Twin

set_option maxHeartbeats 800000 in
theorem moments {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/1000000)
    (ht : 100*exp 2*δ ≤ 0.05) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, MiddleBand k (n+1) →
      ∀ p : ℝ, p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) →
      ∀ g : FixedInput (Fin k) n p, ∀ ε : ℝ, 0 < ε →
      ∃ (j : ℕ) (ρ : ℝ) (S : Settings k n j δ ρ) (η c : ℝ),
        0 < η ∧ η ≤ ε ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
        ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
          (φ : E × Bool ≃ V × Fin (n+1)), Fintype.card V = N →
          Nonempty (StarProfile V E g η) ∧ ∀ P : StarProfile V E g η,
          let u := family S P φ
          let first := permAvg (fun σ => ((u σ).card:ℝ))
          (∀ σ, (u σ).Nonempty →
            ∃ a : V → Fin k, ∀ e : E, a (φ (σ (e,false))).1 ≠ a (φ (σ (e,true))).1) ∧
          c * (Z p k (n+1)^N * exp (N*(-ε))) ≤ q p k^Fintype.card E * first ∧
          permAvg (fun σ => ((u σ).card:ℝ)^2) ≤
            permAvg (fun σ => ((low (groupedNet φ σ) (u σ) δ).card:ℝ)) +
            first * exp (ε*N) + exp (-(N*(0.02/k))) := by
  have sm : δ ≤ 0.001 := by linarith
  filter_upwards [second hd sm ht,profile_expansion 2 hu,fraction 2 hd sm,
    (log_grows (show Tendsto (fun i : ℕ => i) atTop atTop from tendsto_id)).eventually
      (eventually_ge_atTop 4),eventually_gt_atTop (0:ℕ)] with k b e f lg hk
  intro n win p input g ε he
  have w := band lg win
  obtain ⟨j,ρ,pos,b1⟩ := b n win ε he
  obtain ⟨S⟩ := settings hk n j hd pos
  obtain ⟨α,ha,l,margin⟩ := shrink_slack hd he j
  obtain ⟨η,hη,y,e1⟩ := e n p w input g S.α S.ap α ha
  have m := margin η y
  have v : exp η-1 ≤ δ/2 := m.trans (by gcongr; exact min_le_left _ _)
  obtain ⟨c,hc,f1⟩ := f n p w input g η v S
  refine ⟨j,ρ,S,η,c,hη,y.trans l,hc,?_⟩
  filter_upwards [b1,e1,f1,cuts S hk] with N pair expand frac cut
  intro V E _ _ _ _ φ card
  obtain ⟨exist,typed⟩ := expand φ (radius S.α N) card (Nat.le_ceil _)
  refine ⟨exist,?_⟩
  intro P u first
  have bound := cut P φ card m
  refine ⟨fun σ => colouring (bound σ),?_,pair P φ u card input v bound⟩
  have z := g.star_pos
  have q0 := g.qpos
  rw [Fintype.card_fin] at z q0
  obtain ⟨a,t⟩ := typed P
  have r := frac P φ card t
  have le : Z p k (n+1)^N * exp (N*(-ε)) ≤ Z p k (n+1)^N * exp (N*(-α)) :=
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (neg_le_neg l) (Nat.cast_nonneg _))) (by positivity)
  refine (mul_le_mul_of_nonneg_left (le.trans a) hc.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left r (by positivity)

end Response.Regular.Twin
