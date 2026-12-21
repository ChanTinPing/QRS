module

public import SATEnergyPortableTest
public import SATEnergyPortTruth
@[expose] public section

/-! We only have to test the one-sided inequalities for shifted,
universally pullable functions. Shift constants cancel by mass equality. -/
noncomputable section
open scoped Classical ENNReal NNReal Topology BoundedContinuousFunction
open Filter Finset MeasureTheory Response.SATGraph
namespace Response.SATModel.ReverseReport.PortHead
variable {J : Type}

def Lifted (g : CompactPosterior J →ᵇ ℝ) : Prop :=
  ∀ (A : Type) [Fintype A] (u : A → Option J),
    ∃ f : UnitTest A, ∀ q : SimplexRow A, 3 + f.val q.val = g (cutRow u q)

variable [Countable J]

omit [Countable J] in
theorem lift_test (g : C(CompactPosterior J,ℝ)) (hg : Portable g) :
    ∃ (C : ℝ) (f : CompactPosterior J →ᵇ ℝ), 0 < C ∧ Lifted f ∧
      (∀ x, 0 ≤ f x) ∧ (∀ x, f x = 3 + g x / C) := by
  obtain ⟨K,hK,h⟩ := hg
  let C := K + ‖g‖
  have hc : 0 < C := add_pos_of_pos_of_nonneg hK (norm_nonneg _)
  have hk : K ≤ C := le_add_of_nonneg_right (norm_nonneg _)
  let f : CompactPosterior J →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => 3 + g x / C,continuous_const.add (g.continuous.div_const _)⟩
  refine ⟨C,f,hc,?_,?_,fun _ => rfl⟩
  · intro A _ u
    obtain ⟨t,ht,hb,hl⟩ := h A u
    refine ⟨⟨fun x => t x/C,fun x => ?_,fun x y => ?_⟩,fun q => ?_⟩
    · rw [abs_div,abs_of_pos hc,div_le_one hc]
      exact (hb x).trans hk
    · rw [← sub_div,abs_div,abs_of_pos hc,div_le_iff₀ hc,mul_comm]
      exact (hl x y).trans (mul_le_mul_of_nonneg_right hk (sum_nonneg fun _ _ => abs_nonneg _))
    · change 3 + t q.val / C = 3 + g (cutRow u q) / C
      rw [ht]
  · intro x
    have ht : |g x/C| ≤ 1 := by
      rw [abs_div,abs_of_pos hc,div_le_one hc]
      exact (g.norm_coe_le_norm x).trans (le_add_of_nonneg_left hK.le)
    change 0 ≤ 3 + g x / C
    linarith [(abs_le.mp ht).1]

variable {μ ν : Measure (CompactPosterior J)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem portable_le (hm : μ Set.univ = ν Set.univ)
    (h : ∀ g, Lifted g → (∀ x,0 ≤ g x) → (∫ x,g x ∂μ) ≤ ∫ x,g x ∂ν)
    (g : C(CompactPosterior J,ℝ)) (hg : Portable g) :
    (∫ x,g x ∂μ) ≤ ∫ x,g x ∂ν := by
  obtain ⟨C,f,hc,hf,hn,he⟩ := lift_test g hg
  have hq (ρ : Measure (CompactPosterior J)) [IsFiniteMeasure ρ] :
      (∫ x,f x ∂ρ) = ρ.real Set.univ * 3 + (∫ x,g x ∂ρ)/C := by
    simp_rw [he]
    rw [integral_add (integrable_const _) ((g.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).div_const C),integral_const,integral_div,smul_eq_mul]
  have h₀ := h f hf hn
  rw [hq μ,hq ν,Measure.real,Measure.real,hm,add_le_add_iff_left,div_le_div_iff_of_pos_right hc] at h₀
  exact h₀

theorem lifted_ext (hm : μ Set.univ = ν Set.univ)
    (h : ∀ g, Lifted g → (∀ x,0 ≤ g x) → (∫ x,g x ∂μ) ≤ ∫ x,g x ∂ν) : μ = ν := by
  apply portable_ext
  intro g hg
  refine le_antisymm (portable_le hm h g hg) ?_
  have hg' : Portable (-g) := (portableAlgebra J).neg_mem hg
  have hn := portable_le hm h (-g) hg'
  simpa only [neg_apply,integral_neg,neg_le_neg_iff] using hn

#print axioms lifted_ext
end Response.SATModel.ReverseReport.PortHead
