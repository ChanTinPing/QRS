module

public import Response.ER.Samples
public import Response.ER.Endpoints
public import Response.ER.Upper
@[expose] public section
open Real Finset Filter Set
open scoped Topology
noncomputable section
namespace Response.ER

/-- At finite tolerance, sample an ordered list of pairs of independent
uniform vertices. A histogram restriction can be included by setting the
count to zero off that histogram. No condition on a limiting graph law. -/
def Counts (k : ℕ) (d : ℝ) :=
  ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ [Nontrivial (Fin n)],
    ∃ (m r : ℕ) (Z : Delay.Sample (Fin n) m → ℝ),
      |(m:ℝ) - d/2*n| ≤ η*n ∧ (r:ℝ) ≤ η*n ∧
      (∀ a, Z a ≠ 0 → ∃ σ : Fin n → Fin k, (Delay.conflicts a σ).card ≤ r) ∧
      exp (n*score k d - n*η) ≤ mean (Delay.inputs (Fin n) m).w Z ∧
      second (Delay.inputs (Fin n) m).w Z ≤
        exp (n*score k d + n*η)^2 + exp (n*η) * √(second (Delay.inputs (Fin n) m).w Z)

theorem Counts.rare {k : ℕ} {d t : ℝ} (ht : 0 ≤ t) (hd : t < d)
    (hs : 0 ≤ score k d) (h : Counts k d) : Delay.Rare k t := by
  refine ⟨d/2+1,(t+d)/4,by linarith,by linarith,?_⟩
  intro ε δ he hδ
  let η := min (min ε 1) (min ((d-t)/4) (δ/8))
  have hη : 0 < η := by have := sub_pos.mpr hd; unfold η; positivity
  have hl := min_le_left (min ε 1) (min ((d-t)/4) (δ/8))
  have hr := min_le_right (min ε 1) (min ((d-t)/4) (δ/8))
  have h₁ : η ≤ ε := hl.trans (min_le_left _ _)
  have h₂ : η ≤ 1 := hl.trans (min_le_right _ _)
  have h₃ : η ≤ (d-t)/4 := hr.trans (min_le_left _ _)
  have h₄ : η ≤ δ/8 := hr.trans (min_le_right _ _)
  have hN : ∀ᶠ n : ℕ in atTop, log 4 / (δ/2) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [h η hη,hN] with n hn hsize
  intro inst
  obtain ⟨m,r,Z,hm,hR,hZ,hfirst,hpair⟩ := hn
  obtain ⟨hL,hU⟩ := abs_le.mp hm
  refine ⟨m,r,?_,?_,hR.trans (mul_le_mul_of_nonneg_right h₁ (by positivity)),?_⟩
  · linarith only [hL,mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg n)]
  · linarith only [hU,mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg n)]
  apply le_trans _ (Delay.supports Z hZ)
  apply le_trans _ (pruned_bound _ Z (Delay.inputs (Fin n) m).nonneg
    (mul_nonneg (Nat.cast_nonneg n) hs) hfirst hpair)
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<4)]
  calc
    _ = exp (-(δ*n)+log 4) := by rw [exp_add,exp_log (by norm_num)]
    _ ≤ _ := exp_le_exp.mpr (by linarith only
      [(div_le_iff₀ (by positivity : (0:ℝ)<δ/2)).mp hsize,
        mul_le_mul_of_nonneg_right h₄ (Nat.cast_nonneg n)])

theorem sides_of_counts {k : ℕ} (hk : 10000 ≤ k) (hl : 128 ≤ log k)
    (h : ∀ d ∈ Icc (left k) (right k), 0 < score k d → Counts k d) :
    strictSides k (threshold k) := by
  intro t ht
  refine ⟨fun hlt => ?_,above_threshold (by omega)⟩
  obtain ⟨hx,h0,_⟩ := variational_zero hk hl
  obtain ⟨d,h₁,h₂⟩ := exists_between (max_lt hx.1 hlt)
  have hd : d ∈ Icc (left k) (right k) :=
    ⟨(max_lt_iff.mp h₁).1.le,(h₂.trans hx.2).le⟩
  have hp : 0 < score k d := h0 ▸ score_decreases hk hd (Ioo_subset_Icc_self hx) h₂
  exact Delay.binomial (by omega) ht ((h d hd hp).rare ht (max_lt_iff.mp h₁).2 hp.le)

theorem threshold_of_counts
    (h : ∀ᶠ k : ℕ in atTop, ∀ d ∈ Icc (left k) (right k), 0 < score k d → Counts k d) :
    largeColourThreshold := by
  have hl : Tendsto (fun k : ℕ => log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h,eventually_ge_atTop 10000,hl.eventually (eventually_ge_atTop 128)]
    with k hc hk hh
  exact sides_of_counts hk hh hc
end Response.ER
