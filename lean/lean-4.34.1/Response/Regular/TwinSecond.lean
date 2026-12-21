module

public import Response.Regular.TwinNear
public import Response.Regular.TwinCover
public import Response.Regular.PrunedSecond
@[expose] public section

open Finset Real Filter Topology Equiv Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.Twin

theorem band {k n : ℕ} (h : 4 ≤ log (k:ℝ)) (win : MiddleBand k (n+1)) :
    |(n:ℝ)-2*k*log k| ≤ 2*log k := by
  obtain ⟨l,u⟩ := abs_le.mp win
  unfold deficit at l u
  push_cast at l u
  exact abs_le.mpr ⟨by linarith,by linarith⟩

set_option maxHeartbeats 600000 in
theorem second {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 0.001)
    (ht : 100*exp 2*δ ≤ 0.05) :
    ∀ᶠ k : ℕ in atTop, ∀ n, MiddleBand k (n+1) →
      ∀ ε : ℝ, 0 < ε → ∃ (j : ℕ) (ρ : ℝ), 0 < ρ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        {p η : ℝ} {g : FixedInput (Fin k) n p} (P : StarProfile V E g η)
        (φ : E × Bool ≃ V × Fin (n+1)) (u : Perm (E × Bool) → Finset (Msg V k n)),
        Fintype.card V = N → p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) →
        exp η-1 ≤ δ/2 → (∀ σ, Cut P (groupedNet φ σ) (u σ) j δ ρ) →
        permAvg (fun σ => ((u σ).card:ℝ)^2) ≤
          permAvg (fun σ => ((low (groupedNet φ σ) (u σ) δ).card:ℝ)) +
          permAvg (fun σ => ((u σ).card:ℝ)) * exp (ε*N) + exp (-(N*(0.02/k))) := by
  filter_upwards [ordinary_middle hd hu ht,limits 2 hd,
    (log_grows (show Tendsto (fun i : ℕ => i) atTop atTop from tendsto_id)).eventually
      (eventually_ge_atTop 4)] with k result lims lg
  intro n win ε he
  obtain ⟨j,mid⟩ := result (n+1) win
  obtain ⟨ρ,hp,z⟩ := near_bound k he hu
  refine ⟨j,ρ,hp,?_⟩
  filter_upwards [mid,z,eventually_gt_atTop (0:ℕ)] with N ordinary nb pos
  intro V E _ _ _ _ p η g P φ u card input small cut
  have scale := lims n p (band lg win) input
  have w := ordinary (sites φ) (middleFamily V k j δ) card (regular φ)
    (fun _ h => (mem_filter.mp h).2)
  have m : permAvg (fun σ => ((middle (groupedNet φ σ) (u σ) δ).card:ℝ)) ≤
      exp (-(N*(0.02/k))) := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left w
      (exp_pos (-(N*(0.64/k:ℝ)))).le).trans_eq (by rw [← exp_add]; congr 1; ring))
    unfold permAvg pairCount Profile.shuffled
    rw [← mul_div_assoc,Finset.mul_sum]
    refine div_le_div_of_nonneg_right (sum_le_sum fun σ _ => ?_) (by positivity)
    have h := cover P (card.symm ▸ pos) scale hd hu small φ σ _ (cut σ)
    rw [card] at h
    exact h
  have b (σ) := (split (groupedNet φ σ) (u σ) δ).trans
    (add_le_add (add_le_add le_rfl (nb P _ _ j rfl card scale small (cut σ))) le_rfl)
  refine le_trans ?_ (add_le_add le_rfl m)
  have t := Finset.sum_le_sum (s:=univ) (fun σ _ => b σ)
  unfold permAvg
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul] at t
  rw [div_mul_eq_mul_div,← add_div,← add_div]
  exact div_le_div_of_nonneg_right t (by positivity)

end Response.Regular.Twin
