module

public import RegularPruneScale
public import RegularLowError
@[expose] public section

/-! Conversion from tested means to vanishing deleted probability.
The exponential term controls changes on the whole window at once. -/
open Finset Filter Real Equiv Response.ER.Warning
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit.Planted
open Marked Residual Twin

variable {k u j : ℕ} {p δ ρ : ℝ} (g : FixedInput (Fin k) (u+1) p)
    (τ : (n : ℕ) → socket n (u+2) → socket n (u+2))
    (pairs : ∀ᶠ n in admissible (u+2), Function.Involutive (τ n) ∧ ∀ i, τ n i ≠ i)
    (ε : ℕ → ℝ) (S : Settings k (u+1) j δ ρ)

def BoundAt (c : ℝ) (n : ℕ) :=
  ∀ m (φ : Fin m × Bool ≃ socket n (u+2)),
    let X := supportSet k (u+1) p ε n
    testedMean φ X (fun σ y h => ¬ checks S (groupedNet φ σ) y h) ≤
      c * testedMean φ X (fun _ _ _ => True) +
      (exp (n*Low.rate k (u+2) p) * exp (n*(-S.α/8)))

include pairs in
theorem loss_of_bound (hc : 0 < singleConstant k (u+1) p)
    (norm : Normalized τ Prod.swap portPair (singleTilt k (u+1) p ε) (starLaw p))
    (ok : ∀ᶠ n in admissible (u+2), ∀ x ∈ supportSet k (u+1) p ε n, viable x)
    (bound : ∀ c > 0, ∀ᶠ n in admissible (u+2), BoundAt (p:=p) ε S c n) :
    smallLoss τ (singleTilt k (u+1) p ε) (prune τ S) := by
  have top : admissible (u+2) ≤ atTop := inf_le_left
  have neg := tendsto_neg_atTop_atBot.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const (show 0 < S.α/8 by
      have := S.ap
      positivity))
  have small : Tendsto (fun n : ℕ => exp (n*(-S.α/8)) / singleConstant k (u+1) p)
      (admissible (u+2)) (𝓝 0) := by
    simpa only [Function.comp_apply,neg_div,mul_neg,zero_div] using
      ((Real.tendsto_exp_atBot.comp neg).div_const (singleConstant k (u+1) p)).mono_left top
  refine Metric.tendsto_nhds.mpr fun t ht => ?_
  filter_upwards [pairs,ok,bound (t/4) (by positivity),
    norm.total.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)),
    small.eventually (gt_mem_nhds (half_pos ht))] with n hp yes b mass tail
  obtain ⟨m,φ,hφ⟩ := finite_coordinates (τ n) hp.1 hp.2
  rw [Real.dist_eq,sub_zero]
  have z : 0 ≤ ∑ ω, if prune τ S n ω then 0 else
      density (τ n) Prod.swap portPair (singleTilt k (u+1) p ε n) ω := by
    refine sum_nonneg fun ω _ => ?_
    unfold density
    split_ifs <;> first | exact norm.nn _ _ | exact le_rfl
  rw [abs_of_nonneg z]
  unfold prune
  rw [tested_identity τ φ hφ p ε hc yes (checks S)]
  refine (div_le_div_of_nonneg_right (b m φ) (mul_pos (exp_pos _) hc).le).trans_lt ?_
  rw [add_div,mul_div_assoc,tested_total τ φ hφ p ε hc yes,mul_div_mul_left _ _ (exp_pos _).ne']
  have bnd := mul_lt_mul_of_pos_left mass (show 0 < t/4 by positivity)
  exact (add_lt_add bnd tail).trans_eq (by ring)

#print axioms loss_of_bound
end Response.Regular.PairingLimit.Planted
