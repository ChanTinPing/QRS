module

public import Response.Regular.Classify
public import Response.Regular.NearMiddle
@[expose] public section

open Finset Real Filter Topology Response.ER Response.ER.Profile
noncomputable section
namespace Response.Regular

variable {V I C : Type} [Fintype V] [Fintype I] [Fintype C]
    [DecidableEq V] [DecidableEq I] [DecidableEq C]

omit [Fintype V] [Fintype C] [DecidableEq V] in
theorem pair_count_sum (v : I × Bool → V) (s : Finset (V → C × C)) (r : ℝ) :
    pairCount v s r = ∑ a ∈ s, Profile.shuffled (a ∘ v) (budget clash r) := by
  unfold pairCount Profile.shuffled
  rw [sum_comm,sum_div]
  rfl

omit [DecidableEq V] in
theorem all_pair_types (v : I × Bool → V) (s : Finset (V → C × C))
    (r : ℝ) {B : ℝ} (nonneg : 0 ≤ B)
    (localBound : ∀ a ∈ s, pairCount v (s.filter fun b => histogram b = histogram a) r ≤ B) :
    pairCount v s r ≤ ((Fintype.card V:ℝ)+1)^Fintype.card (C × C) * B := by
  rw [pair_count_sum]
  exact histogram_sum s id _ nonneg (fun a h => (pair_count_sum v _ r).symm.trans_le
    (localBound a h))

theorem all_middle_types {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 0.001)
    (ht : 100*exp 2*δ ≤ 0.05) :
    ∀ᶠ k : ℕ in atTop, ∀ d, MiddleBand k d →
      ∃ n : ℕ, ∀ {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
        (v : I × Bool → V) (s : Finset (V → Fin k × Fin k)), (∀ x, histogram v x = d) →
        (∀ a ∈ s, ∃ p : Probe.Law (Fin k × Fin k), Typical V p (histogram a) ∧
          AlmostUnit (balancedMatrix k p) n ∧ MiddleCase δ (balancedMatrix k p)) →
        pairCount v s 0 ≤ ((Fintype.card V:ℝ)+1)^(k*k) *
          (((d:ℝ)*Fintype.card V+1)^(k*k) * exp (Fintype.card V * (0.61/k))) := by
  filter_upwards [near_middle hδ hu ht] with k result
  intro d win
  obtain ⟨n,good⟩ := result d win
  refine ⟨n,?_⟩
  intro V I _ _ _ _ v s reg types
  rw [← show Fintype.card (Fin k × Fin k) = k*k by simp only [Fintype.card_prod,Fintype.card_fin]]
  refine all_pair_types v s 0 (by positivity) ?_
  intro a ha
  obtain ⟨p,hp,b,m⟩ := types a ha
  obtain ⟨pos,bound⟩ := good p b m
  refine (ordinary_pair_bound v _ p reg ?_ pos).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _))) (by positivity))
  intro c hc
  rw [(mem_filter.mp hc).2]
  exact hp

end Response.Regular
