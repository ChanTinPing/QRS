module

public import SATReverseActualFiniteWordLimit
@[expose] public section

noncomputable section
open scoped Classical Topology NNReal BoundedContinuousFunction
open Filter Finset MeasureTheory
namespace Response.SATModel.ReverseReport.PortHead
variable {W J D I : Type} [Fintype W] [Fintype D] [Countable J]

def clip (b : ℝ) (a : W → ℝ) (w : W) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (a w / b)

omit [Fintype W] in
theorem clip_tendsto (F : Filter I) (b : ℝ) (a : I → W → ℝ) (a₀ : W → ℝ)
    (ha : ∀ w, Tendsto (fun i => a i w) F (𝓝 (a₀ w))) :
    Tendsto (fun i => clip b (a i)) F (𝓝 (clip b a₀)) := by
  refine tendsto_pi_nhds.mpr fun w => ?_
  exact (show Continuous (Set.projIcc (0:ℝ) 1 zero_le_one)
    from continuous_projIcc).continuousAt.tendsto.comp ((ha w).div_const b)

omit [Fintype W] in
theorem clip_mul {b : ℝ} (hb : 0 < b) (a : W → ℝ) (w : W)
    (ha : 0 ≤ a w ∧ a w ≤ b) : b * (clip b a w : ℝ) = a w := by
  have h : a w / b ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg ha.1 hb.le,(div_le_one hb).mpr ha.2⟩
  unfold clip
  rw [Set.projIcc_of_mem _ h]
  exact mul_div_cancel₀ _ hb.ne'


def weight (tags : W → D → J) (a : W → ℝ) (q : D → CompactPosterior J) (w : W) : ℝ≥0 :=
  (a w).toNNReal * ∏ k, compactPosteriorCoeff (tags w k) (q k)

def charge (tags : W → D → J) (out : W → J) (a : W → ℝ) (g : CompactPosterior J →ᵇ ℝ)
    (Γ : D → ProbabilityMeasure (CompactPosterior J)) : ℝ :=
  ∫ q, finiteLikelihoodWeightedReport out g (weight tags a q) ∂(ProbabilityMeasure.pi Γ : Measure _)

omit [Countable J] in
theorem box (tags : W → D → J) (out : W → J) (g : CompactPosterior J →ᵇ ℝ)
    {b : ℝ} (hb : 0 < b) (a : W → ℝ) (ha : ∀ w, 0 ≤ a w ∧ a w ≤ b)
    (Γ : D → ProbabilityMeasure (CompactPosterior J)) :
    (∫ q, actualFiniteWordTest ⟨b,hb.le⟩ tags out g (clip b a,q) ∂(ProbabilityMeasure.pi Γ : Measure _)) =
      charge tags out a g Γ := by
  apply integral_congr_ae
  filter_upwards with q
  apply congrArg (finiteLikelihoodWeightedReport out g)
  funext w
  unfold weightedWordLikelihood weight
  apply congrArg (fun z : ℝ≥0 => z * ∏ d, compactPosteriorCoeff (tags w d) (q d))
  apply NNReal.eq
  change b * ((clip b a w : ℝ).toNNReal : ℝ) = ((a w).toNNReal : ℝ)
  rw [Real.coe_toNNReal _ (clip b a _).property.1,clip_mul hb _ _ (ha w),Real.coe_toNNReal _ (ha w).1]

theorem limit (F : Filter I) (tags : W → D → J) (out : W → J)
    (g : CompactPosterior J →ᵇ ℝ)
    (a : I → W → ℝ) (a₀ : W → ℝ)
    (ha : ∀ w, Tendsto (fun i => a i w) F (𝓝 (a₀ w)))
    (ha₀ : ∀ w, 0 ≤ a₀ w) (han : ∀ᶠ i in F, ∀ w, 0 ≤ a i w)
    (Γ : I → D → ProbabilityMeasure (CompactPosterior J))
    (Γ₀ : D → ProbabilityMeasure (CompactPosterior J))
    (hΓ : ∀ k,Tendsto (fun i => Γ i k) F (𝓝 (Γ₀ k))) :
    Tendsto (fun i => charge tags out (a i) g (Γ i)) F (𝓝 (charge tags out a₀ g Γ₀)) := by
  let b := (∑ w, a₀ w) + 1
  have hb : 0 < b := add_pos_of_nonneg_of_pos (sum_nonneg fun w _ => ha₀ w) one_pos
  have ht (w : W) : a₀ w < b :=
    (single_le_sum (fun i _ => ha₀ i) (mem_univ w)).trans_lt (lt_add_one _)
  have hc := actualFiniteWordTest_joint_limit F ⟨b,hb.le⟩ tags out g _ _
    (clip_tendsto F b a a₀ ha) Γ Γ₀ hΓ
  rw [box tags out g hb _ (fun w => ⟨ha₀ w,(ht w).le⟩)] at hc
  refine hc.congr' ?_
  have he : ∀ᶠ i in F, ∀ w, a i w ≤ b :=
    eventually_all.mpr (fun w => (ha w).eventually (ge_mem_nhds (ht w)))
  filter_upwards [han,he] with i h₁ h₂
  exact box tags out g hb _ (fun w => ⟨h₁ w,h₂ w⟩) _

#print axioms limit
end Response.SATModel.ReverseReport.PortHead
