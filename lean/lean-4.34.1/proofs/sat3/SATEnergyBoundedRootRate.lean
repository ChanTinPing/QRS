module

public import SATEnergyActualMarkedReservoir
public import Mathlib.Analysis.SpecialFunctions.Sqrt
@[expose] public section

/-!
# A fixed rooted matching queue spends vanishing original mass

For at most N genuine reveals with degree bound D, the actual
bin counts give the first three losses; the conditional word-profile
comparison contributes the final term. Here N is a fixed window
budget, not a scale allowed to grow with t.
-/
noncomputable section
open Filter Topology
namespace Response.SATModel.EnergyBridge

def boundedRootReadRate (t N D : ℕ) (B : ℝ) : ℝ :=
  (t:ℝ)^300/((t:ℝ)^390-2*N) + (2*N+(2*N+1)*D:ℕ)/(t:ℝ)^390 +
    B/Real.sqrt ((t:ℝ)^400)

set_option maxRecDepth 4096 in
theorem boundedRootReadRate_zero (N D : ℕ) (B : ℝ) :
    Tendsto (fun t : ℕ => boundedRootReadRate t N D B) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have H (k : ℕ) (hk : k ≠ 0) : Tendsto (fun t : ℕ => ((t:ℝ)^k)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp ((tendsto_pow_atTop hk).comp ht)
  have h390 := H 390 (by decide)
  have h90 := H 90 (by decide)
  have hden : Tendsto (fun t : ℕ => 1-(2*(N:ℝ))*((t:ℝ)^390)⁻¹) atTop (𝓝 1) := by
    simpa using (h390.const_mul (2*(N:ℝ))).const_sub 1
  have hQ := h90.div hden one_ne_zero
  have hlin := h390.const_mul ((2*N+(2*N+1)*D:ℕ):ℝ)
  have hS : Tendsto (fun t : ℕ => B*(Real.sqrt ((t:ℝ)^400))⁻¹) atTop (𝓝 0) := by
    have hp := (tendsto_pow_atTop (show 400≠0 by decide)).comp ht
    simpa using ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp (Real.tendsto_sqrt_atTop.comp hp)).const_mul B
  have h := (hQ.add hlin).add hS
  simp only [zero_div,mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with t ht'
  unfold boundedRootReadRate
  change ((t:ℝ)^90)⁻¹/(1-(2*(N:ℝ))*((t:ℝ)^390)⁻¹) +
      (((2*N+(2*N+1)*D:ℕ):ℝ)*((t:ℝ)^390)⁻¹) +
      B*(Real.sqrt ((t:ℝ)^400))⁻¹ = _
  simp only [div_eq_mul_inv (B:ℝ),div_eq_mul_inv (↑(2*N+(2*N+1)*D:ℕ):ℝ)]
  congr 1
  congr 1
  have ht0 : (t:ℝ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  have hden' : 1-(2*(N:ℝ))*((t:ℝ)^390)⁻¹ =
      ((t:ℝ)^390-2*N)/((t:ℝ)^390) := by
    field_simp [ht0]
  rw [hden',div_div_eq_mul_div]
  have hh : ((t:ℝ)^90)⁻¹*(t:ℝ)^390=(t:ℝ)^300 := by
    rw [show (390:ℕ)=90+300 by decide,pow_add,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ ht0),one_mul]
  rw [hh]

#print axioms boundedRootReadRate_zero
end Response.SATModel.EnergyBridge
