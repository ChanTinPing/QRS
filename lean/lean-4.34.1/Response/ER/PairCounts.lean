module

public import Response.ER.Counts
public import Response.ER.Price
@[expose] public section
open Equiv Response.Regular
open Real Finset Filter Set
open scoped Topology
noncomputable section
namespace Response.ER

open Profile

/-- A finite-tolerance certificate on a single prescribed degree list.
The pair count and both of its moments use the uniform permutation law. -/
def PairCounts (k : ℕ) (d : ℝ) :=
  ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ [Nontrivial (Fin n)],
    ∃ (m r K : ℕ) (w : Slots m → Fin n) (h : Fin n → Fin K) (val : Fin K → ℕ)
      (p : Probe.Law (Fin K)) (Z : Perm (Slots m) → ℝ),
      |(m:ℝ) - d/2*n| ≤ η*n ∧ (r:ℝ) ≤ η*n ∧
      Function.Injective val ∧ histogram w = val ∘ h ∧ Typical (Fin n) p (histogram h) ∧
      n * penalty d p val + K * log ((n:ℝ)+1) ≤ n*η ∧
      (∀ e, Z e ≠ 0 → ∃ σ : Fin n → Fin k, (Delay.conflicts (read (w ∘ e)) σ).card ≤ r) ∧
      exp (n*score k d - n*η) ≤ mean (permWeight m) Z ∧
      second (permWeight m) Z ≤ exp (n*score k d + n*η)^2 + exp (n*η) * √(second (permWeight m) Z)

theorem PairCounts.rare {k : ℕ} {d t : ℝ} (ht : 0 ≤ t) (hd : t < d)
    (hs : 0 ≤ score k d) (h : PairCounts k d) : Delay.Rare k t := by
  refine ⟨d/2+1,(t+d)/4,by linarith,by linarith,?_⟩
  intro ε δ he hδ
  let η := min (min ε 1) (min ((d-t)/4) (δ/10))
  have hη : 0 < η := by have := sub_pos.mpr hd; unfold η; positivity
  have hl := min_le_left (min ε 1) (min ((d-t)/4) (δ/10))
  have hr := min_le_right (min ε 1) (min ((d-t)/4) (δ/10))
  have h₁ : η ≤ ε := hl.trans (min_le_left _ _)
  have h₂ : η ≤ 1 := hl.trans (min_le_right _ _)
  have h₃ : η ≤ (d-t)/4 := hr.trans (min_le_left _ _)
  have h₄ : η ≤ δ/10 := hr.trans (min_le_right _ _)
  have hN : ∀ᶠ n : ℕ in atTop, log 4 / (δ/2) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [h η hη,hN] with n hn hsize
  intro inst
  obtain ⟨m,r,K,w,a,v,p,Z,hm,hR,hv,hw,hp,hcost,hZ,hfirst,hpair⟩ := hn
  obtain ⟨hL,hU⟩ := abs_le.mp hm
  refine ⟨m,r,?_,?_,hR.trans (mul_le_mul_of_nonneg_right h₁ (by positivity)),?_⟩
  · linarith only [hL,mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg n)]
  · linarith only [hU,mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg n)]
  have hp' := affordable (d := d) (s := n*η) (by linarith) w a v hw p hp
    (by simpa using hcost)
  have hb := pruned_bound (permWeight m) Z (Probe.uniform _).nonneg
    (mul_nonneg (Nat.cast_nonneg n) hs) hfirst hpair
  apply le_trans _ (Profile.forget (d := d) (by linarith) w a v hv hw Z hZ)
  apply le_trans _ (mul_le_mul hp' hb (by positivity) ((exp_pos _).le.trans hp'))
  rw [← mul_div_assoc,← exp_add,le_div_iff₀ (by norm_num : (0:ℝ)<4)]
  calc
    _ = exp (-(δ*n)+log 4) := by rw [exp_add,exp_log (by norm_num)]
    _ ≤ _ := exp_le_exp.mpr (by linarith only
      [(div_le_iff₀ (by positivity : (0:ℝ)<δ/2)).mp hsize,
        mul_le_mul_of_nonneg_right h₄ (Nat.cast_nonneg n)])

theorem sides_of_pair_counts {k : ℕ} (hk : 10000 ≤ k) (hl : 128 ≤ log k)
    (h : ∀ d ∈ Icc (left k) (right k), 0 < score k d → PairCounts k d) :
    strictSides k (threshold k) := by
  intro t ht
  refine ⟨fun hlt => ?_,above_threshold (by omega)⟩
  obtain ⟨hx,h0,_⟩ := variational_zero hk hl
  obtain ⟨d,h₁,h₂⟩ := exists_between (max_lt hx.1 hlt)
  have hd : d ∈ Icc (left k) (right k) :=
    ⟨(max_lt_iff.mp h₁).1.le,(h₂.trans hx.2).le⟩
  have hp : 0 < score k d := h0 ▸ score_decreases hk hd (Ioo_subset_Icc_self hx) h₂
  exact Delay.binomial (by omega) ht ((h d hd hp).rare ht (max_lt_iff.mp h₁).2 hp.le)

theorem threshold_of_pair_counts
    (h : ∀ᶠ k : ℕ in atTop, ∀ d ∈ Icc (left k) (right k), 0 < score k d → PairCounts k d) :
    largeColourThreshold := by
  have hl : Tendsto (fun k : ℕ => log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h,eventually_ge_atTop 10000,hl.eventually (eventually_ge_atTop 128)]
    with k hc hk hh
  exact sides_of_pair_counts hk hh hc
end Response.ER
