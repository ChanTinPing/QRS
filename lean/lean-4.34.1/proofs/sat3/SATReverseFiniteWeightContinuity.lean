module

public import SATReverseCountablePosteriorCompact
@[expose] public section

/-! Fixed d, fixed finite set of latent words. The posterior of the
outgoing symbol is a likelihood ratio. In the sampled report law it
must be tested **with the likelihood weight**. This weighted test
is continuous even where the posterior ratio alone is discontinuous. -/
noncomputable section
open scoped Classical BigOperators Topology NNReal BoundedContinuousFunction
open Set Filter Finset
namespace Response.SATModel.ReverseReport

variable {W J : Type*} [Fintype W]

def finiteLikelihoodTotal (a : W→ℝ≥0) : ℝ := ∑ w, (a w : ℝ)

def finiteLikelihoodAt (tag : W→J) (j : J) (a : W→ℝ≥0) : ℝ :=
  ∑ w, if tag w=j then (a w : ℝ) else 0

theorem finiteLikelihoodTotal_nonneg (a : W→ℝ≥0) : 0≤finiteLikelihoodTotal a :=
  sum_nonneg fun _ _=>NNReal.coe_nonneg _

theorem finiteLikelihoodAt_nonneg (tag : W→J) (j : J) (a : W→ℝ≥0) :
    0≤finiteLikelihoodAt tag j a :=
  sum_nonneg fun w _=>by split <;> positivity

theorem finiteLikelihoodAt_le (tag : W→J) (j : J) (a : W→ℝ≥0) :
    finiteLikelihoodAt tag j a≤finiteLikelihoodTotal a :=
  sum_le_sum fun w _=>by split <;> simp

theorem finiteLikelihood_sum_le (tag : W→J) (a : W→ℝ≥0) (Q : Finset J) :
    ∑ j∈Q,finiteLikelihoodAt tag j a≤finiteLikelihoodTotal a := by
  unfold finiteLikelihoodAt finiteLikelihoodTotal
  rw [sum_comm]
  apply sum_le_sum
  intro w hw
  rw [sum_ite_eq]
  split
  · exact le_rfl
  · exact NNReal.coe_nonneg _

def finiteOutgoingPosterior (tag : W→J) (a : W→ℝ≥0) : CompactPosterior J :=
  ⟨fun j=>⟨finiteLikelihoodAt tag j a / finiteLikelihoodTotal a,by
    constructor
    · exact div_nonneg (finiteLikelihoodAt_nonneg tag j a) (finiteLikelihoodTotal_nonneg a)
    · by_cases h : finiteLikelihoodTotal a=0
      · simp [h]
      · exact (div_le_one (lt_of_le_of_ne (finiteLikelihoodTotal_nonneg a) (Ne.symm h))).mpr
          (finiteLikelihoodAt_le tag j a)⟩,by
      intro Q
      change (∑ j∈Q,finiteLikelihoodAt tag j a / finiteLikelihoodTotal a)≤1
      by_cases h : finiteLikelihoodTotal a=0
      · simp [h]
      · rw [← sum_div]
        exact (div_le_one (lt_of_le_of_ne (finiteLikelihoodTotal_nonneg a) (Ne.symm h))).mpr
          (finiteLikelihood_sum_le tag a Q)⟩

theorem finiteLikelihoodTotal_continuous : Continuous (finiteLikelihoodTotal (W:=W)) :=
  continuous_finsetSum _ fun _ _=>NNReal.continuous_coe.comp (continuous_apply _)

theorem finiteLikelihoodAt_continuous (tag : W→J) (j : J) :
    Continuous (finiteLikelihoodAt tag j) := by
  unfold finiteLikelihoodAt
  apply continuous_finsetSum
  intro w hw
  split
  · exact NNReal.continuous_coe.comp (continuous_apply _)
  · exact continuous_const

theorem finiteOutgoingPosterior_continuousAt (tag : W→J) (a : W→ℝ≥0)
    (h : finiteLikelihoodTotal a≠0) : ContinuousAt (finiteOutgoingPosterior tag) a := by
  rw [ContinuousAt,tendsto_subtype_rng,tendsto_pi_nhds]
  intro j
  apply tendsto_subtype_rng.2
  exact ((finiteLikelihoodAt_continuous tag j).continuousAt).div
    finiteLikelihoodTotal_continuous.continuousAt h

def finiteLikelihoodWeightedReport (tag : W→J) (f : CompactPosterior J→ᵇ ℝ) (a : W→ℝ≥0) : ℝ :=
  finiteLikelihoodTotal a * f (finiteOutgoingPosterior tag a)

theorem finiteLikelihoodWeightedReport_continuous (tag : W→J) (f : CompactPosterior J→ᵇ ℝ) :
    Continuous (finiteLikelihoodWeightedReport tag f) := by
  rw [continuous_iff_continuousAt]
  intro a
  by_cases h : finiteLikelihoodTotal a=0
  · have hVal : finiteLikelihoodWeightedReport tag f a=0 := by
      simp [finiteLikelihoodWeightedReport,h]
    change Tendsto _ _ (𝓝 _)
    rw [hVal]
    refine squeeze_zero_norm (a:=fun x=>finiteLikelihoodTotal x*‖f‖) ?_ ?_
    · intro x
      unfold finiteLikelihoodWeightedReport
      rw [norm_mul,Real.norm_of_nonneg (finiteLikelihoodTotal_nonneg _)]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (finiteLikelihoodTotal_nonneg _)
    · simpa only [h,zero_mul] using ((finiteLikelihoodTotal_continuous.continuousAt (x:=a)).mul_const ‖f‖).tendsto
  · exact finiteLikelihoodTotal_continuous.continuousAt.mul
      (f.continuous.continuousAt.comp (finiteOutgoingPosterior_continuousAt tag a h))

#print axioms finiteLikelihoodWeightedReport_continuous
end Response.SATModel.ReverseReport

