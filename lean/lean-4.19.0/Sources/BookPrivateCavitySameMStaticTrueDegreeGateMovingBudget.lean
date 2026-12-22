module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostMovingPair
public import BookPrivateCavitySameMStaticTrueDegreeGateSharpHarmonic
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookPrivateCavity JSP960.RemovalTerminalLaw
open Real Filter
open scoped Topology
noncomputable section

theorem degree_gate_moving_stripe_factor (N M i : ℕ) (γ : ℝ)
    (hn : 0<N) (hp : 0<sharedBFLp N i) :
    sharedBFLζ N M γ i = (N:ℝ)^(1/(M:ℝ)-γ) / Real.sqrt (sharedBFLD N i) := by
  have hN : (0:ℝ)<N := by exact_mod_cast hn
  unfold sharedBFLζ sharedBFLD bflNoiseZeta
  change _ / sharedBFLp N i = _
  rw [Real.sqrt_mul hN.le,Real.sqrt_sq hp.le,Real.sqrt_eq_rpow,
    ←Real.rpow_add hN]
  rw [show -γ + (-(1/2:ℝ)+1/(M:ℝ)) = (1/(M:ℝ)-γ)-1/2 by ring,
    Real.rpow_sub hN,div_div]

theorem degree_gate_sharp_prefix_cut_powers (N : ℝ) (hN : 1≤N)
    (γ : ℝ) (hγ : 0≤γ) :
    N^(-(2:ℝ)/7+1/10000000000-γ) ≤ N^(-(1:ℝ)/4) ∧
      N^(-(3:ℝ)/11+1/10000000000-γ) ≤ N^(-(1:ℝ)/4) ∧
      N^(-(1:ℝ)/3+1/10000000000-γ) ≤ N^(-(1:ℝ)/4) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    apply Real.rpow_le_rpow_of_exponent_le hN
    linarith only [hγ]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
