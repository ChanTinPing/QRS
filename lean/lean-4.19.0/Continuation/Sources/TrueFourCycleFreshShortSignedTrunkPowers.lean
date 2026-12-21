module

public import TrueFourCycleFreshShortNativeSignedTransport
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter NormedSpace
open scoped BigOperators Topology
noncomputable section

/-- The normalized clock simplex contributes -(S-u) to each
signed step. The factorial and sign come from the same real
power series, without replacing any step by its absolute row mass. -/
theorem off_fresh_signed_trunk_power_series {I : Type*} [Fintype I] [DecidableEq I]
    (A : OffShortEnd I) (s : ℝ) (f : I→ℝ) (i : I) :
    Tendsto (fun k : ℕ => ∑ j∈Finset.range k,
      ((j.factorial:ℝ)⁻¹*(-s)^j)*(A^j) f i)
      atTop (𝓝 ((exp ℝ ((-s) • A)) f i)) := by
  let B : OffShortEnd I := (-s) • A
  let g (j : ℕ) : OffShortEnd I := ((j.factorial:ℝ)⁻¹) • B^j
  have hg : HasSum g (exp ℝ B) := exp_series_hasSum_exp' B
  have hC : Continuous (fun L : OffShortEnd I=>L f i) :=
    (continuous_apply i).comp (continuous_id.clm_apply continuous_const)
  have hT := ((hC.tendsto (exp ℝ B)).comp hg.tendsto_sum_nat)
  apply hT.congr'
  apply Filter.Eventually.of_forall
  intro k
  change (∑ j∈Finset.range k, g j) f i =
    ∑ j∈Finset.range k, ((j.factorial:ℝ)⁻¹*(-s)^j)*(A^j) f i
  simp only [ContinuousLinearMap.sum_apply,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp only [g,B,smul_pow,smul_smul,ContinuousLinearMap.smul_apply,Pi.smul_apply,smul_eq_mul]

end
end JSP960.TrueFourCycle
