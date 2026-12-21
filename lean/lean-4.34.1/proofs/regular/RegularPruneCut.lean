module

public import RegularPruneDefs
public import RegularPruneFrequency
public import RegularSurvivorsForest
@[expose] public section

/-! The cycle test supplies the forest condition separately. No common
histogram is required of two retained messages. -/
open Finset Filter Real Equiv Response.ER.Warning
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit.Planted
open Marked Residual Twin

variable {k d j : ℕ} {p η δ ρ : ℝ}

theorem mixed_survivors (g : FixedInput (Fin k) d p) (win : Limits k d p δ)
    (hu : δ ≤ 0.001) (small : exp η-1 ≤ min δ (1/((j:ℝ)+1))/2)
    (τ : (n : ℕ) → socket n (d+1) → socket n (d+1))
    (ε : ℕ → ℝ) (S : Settings k d j δ ρ)
    (reg : ∀ᶠ n in admissible (d+1), ∀ x : Fin n → Star k (d+1),
      singleTilt k d p ε n (histogram x) ≠ 0 → RegularTape g η x) :
    ∀ᶠ n in admissible (d+1), ∀ m (φ : Fin m × Bool ≃ socket n (d+1)),
      (∀ a b, τ n (φ (a,b)) = φ (a,!b)) → ∀ σ,
        MixedCut (groupedNet φ σ)
          (survivors τ (singleTilt k d p ε) (prune τ S) (φ.permCongr σ)) j δ ρ := by
  have kk := g.many
  rw [Fintype.card_fin] at kk
  have hk : 0 < k := by omega
  have top : admissible (d+1) ≤ atTop := inf_le_left
  filter_upwards [reg,(S.check hk).filter_mono top,
    (eventually_gt_atTop 0).filter_mono top] with n ok z pos m φ hτ σ
  obtain ⟨hb,cost,bit,rad⟩ := z
  have ht := S.tp
  refine satisfies_frequencies (s:=S.α*n) (r:=radius S.α n) (t:=S.τ*n) hk φ σ S.lp hb
    (by positivity) ?_ ?_ ?_ _ ?_
  · simpa only [Fintype.card_prod,Fintype.card_fin] using cost
  · simpa only [Fintype.card_prod,Fintype.card_fin] using bit
  · simpa only [Fintype.card_fin] using rad
  intro y hy
  have no := survivors_unexposed τ φ hτ σ (singleTilt k d p ε) (prune τ S) y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨paired,nonzero⟩ := tape_retained τ φ hτ σ _ _ x hx
  have P := ok x nonzero
  have e : inTape (groupedNet φ σ) (outTape x) = x := paired
  have Q : RegularTape g η (inTape (groupedNet φ σ) (outTape x)) := by rwa [e]
  have keep : checks S (groupedNet φ σ) (outTape x) (centreTape x) :=
    (mem_filter.mp hx).2.2.1 _ rfl (mate_permCongr φ (τ n) hτ σ).symm
  have mrg := small.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have bnd := Q.centre_bounds win hu mrg
  refine ⟨?_,?_,bnd.2.1,bnd.1,fun a ha => RegularTape.frequency rfl Q ?_ ha⟩
  · rw [hard,e]
    exact paired_valid φ σ x P.live paired
  · rw [hard,e]
    exact ⟨no,keep⟩
  rw [Fintype.card_fin,show (k:ℝ)/n*(2*(S.τ*n)) = 2*k*S.τ by field_simp]
  linarith only [small,S.tiny]

#print axioms mixed_survivors
end Response.Regular.PairingLimit.Planted
