module

public import SATEnergyPartialProjection
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
@[expose] public section

/-! A test algebra on the countable compact posterior cube. Membership
requires one uniform Lipschitz budget for pulling a test back along *all*
finite cuts, including cuts with discarded or coinciding labels. -/
noncomputable section
open scoped Classical ENNReal Topology BoundedContinuousFunction
open MeasureTheory Finset Response.SATGraph
namespace Response.SATModel.ReverseReport
set_option maxHeartbeats 330000

variable {J : Type}

def Portable (g : C(CompactPosterior J,ℝ)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (A : Type) [Fintype A] (u : A → Option J),
    ∃ f : (A → ℝ) → ℝ, (∀ q : SimplexRow A, f q.val = g (cutRow u q)) ∧
      (∀ x, |f x| ≤ C) ∧ ∀ x y, |f x - f y| ≤ C * ∑ i, |x i-y i|

theorem Portable.scale {g : C(CompactPosterior J,ℝ)} (h : Portable g) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Type) [Fintype A] (u : A → Option J),
      ∃ f : UnitTest A, ∀ q : SimplexRow A, C * f.val q.val = g (cutRow u q) := by
  obtain ⟨C,hC,hs⟩ := h
  refine ⟨C,hC,fun A _ u => ?_⟩
  obtain ⟨f,hf,hb,hl⟩ := hs A u
  refine ⟨⟨fun x => f x / C,fun x => ?_,fun x y => ?_⟩,fun q => ?_⟩
  · rw [abs_div,abs_of_pos hC,div_le_iff₀ hC,one_mul]
    exact hb x
  · rw [← sub_div,abs_div,abs_of_pos hC,div_le_iff₀ hC,mul_comm]
    exact hl x y
  · exact (mul_div_cancel₀ (f q.val) hC.ne').trans (hf q)

theorem portable_const (r : ℝ) : Portable (ContinuousMap.const (CompactPosterior J) r) := by
  refine ⟨|r|+1,by positivity,fun A _ u => ⟨fun _ => r,fun _ => rfl,
    fun _ => by linarith,fun x y => ?_⟩⟩
  rw [sub_self,abs_zero]
  exact mul_nonneg (by positivity) (sum_nonneg (fun _ _ => abs_nonneg _))

theorem Portable.add {g h : C(CompactPosterior J,ℝ)} (hg : Portable g) (hh : Portable h) :
    Portable (g+h) := by
  obtain ⟨C,hC,h₁⟩ := hg
  obtain ⟨D,hD,h₂⟩ := hh
  refine ⟨C+D,by positivity,fun A _ u => ?_⟩
  obtain ⟨f,ef,bf,lf⟩ := h₁ A u
  obtain ⟨r,er,br,lr⟩ := h₂ A u
  refine ⟨fun x => f x+r x,fun q => congrArg₂ (·+·) (ef q) (er q),
    fun x => (abs_add_le _ _).trans (add_le_add (bf x) (br x)),fun x y => ?_⟩
  rw [add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (lf x y) (lr x y))

theorem Portable.mul {g h : C(CompactPosterior J,ℝ)} (hg : Portable g) (hh : Portable h) :
    Portable (g*h) := by
  obtain ⟨C,hC,h₁⟩ := hg
  obtain ⟨D,hD,h₂⟩ := hh
  refine ⟨2*C*D,by positivity,fun A _ u => ?_⟩
  obtain ⟨f,ef,bf,lf⟩ := h₁ A u
  obtain ⟨r,er,br,lr⟩ := h₂ A u
  refine ⟨fun x => f x*r x,fun q => congrArg₂ (·*·) (ef q) (er q),
    fun x => ?_,fun x y => ?_⟩
  · rw [abs_mul]
    exact (mul_le_mul (bf x) (br x) (abs_nonneg _) hC.le).trans (by nlinarith)
  · rw [show f x*r x - f y*r y = (f x-f y)*r x + f y*(r x-r y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add
      (mul_le_mul (lf x y) (br x) (abs_nonneg _) ((abs_nonneg _).trans (lf x y)))
      (mul_le_mul (bf y) (lr x y) (abs_nonneg _) hC.le)).trans_eq (by ring)

def portableAlgebra (J : Type) : Subalgebra ℝ C(CompactPosterior J,ℝ) where
  carrier := {g | Portable g}
  add_mem' := fun hp hq => Portable.add hp hq
  mul_mem' := fun hp hq => Portable.mul hp hq
  one_mem' := portable_const 1
  zero_mem' := portable_const 0
  algebraMap_mem' := portable_const

def coordTest (j : J) : C(CompactPosterior J,ℝ) :=
  ⟨fun q => (q.val j : ℝ),
   continuous_subtypeVal.comp ((continuous_apply j).comp continuous_subtypeVal)⟩

theorem portable_coordinate (j : J) : Portable (coordTest j) := by
  refine ⟨1,one_pos,fun A _ u => ?_⟩
  let t := fun x : A → ℝ => fibreWeight u x (some j)
  refine ⟨fun x => min (max (t x) 0) 1,fun q => ?_,fun x => ?_,fun x y => ?_⟩
  · have h : t q.val ∈ Set.Icc (0:ℝ) 1 := ((cutRow u q).val j).property
    dsimp only
    rw [max_eq_left h.1,min_eq_left h.2]
    rfl
  · rw [abs_of_nonneg (le_min (le_max_right _ _) zero_le_one)]
    exact min_le_right _ _
  · rw [one_mul]
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
      · unfold t fibreWeight
        rw [← Finset.sum_sub_distrib]
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum_of_subset_of_nonneg
          (subset_univ _) (fun _ _ _ => abs_nonneg _))
      · rw [sub_self,abs_zero]
        exact sum_nonneg (fun _ _ => abs_nonneg _)
    · rw [sub_self,abs_zero]
      exact sum_nonneg (fun _ _ => abs_nonneg _)

theorem portable_separates (J : Type) : (portableAlgebra J).SeparatesPoints := by
  intro q r h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (show q.val ≠ r.val from fun he => h (Subtype.ext he))
  exact ⟨⇑(coordTest j),⟨coordTest j,portable_coordinate j,rfl⟩,fun he => hj (Subtype.ext he)⟩

variable [Countable J]

theorem portable_integral_continuous (μ : Measure (CompactPosterior J)) [IsFiniteMeasure μ] :
    Continuous (fun g : C(CompactPosterior J,ℝ) => ∫ q,g q ∂μ) := by
  refine (LipschitzWith.of_dist_le_mul (K := (μ.real Set.univ).toNNReal) ?_).continuous
  intro f g
  rw [dist_eq_norm,dist_eq_norm,Real.coe_toNNReal _ (measureReal_nonneg),
    ← integral_sub (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),mul_comm]
  exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall
    fun x => (f-g).norm_coe_le_norm x)

theorem portable_ext {μ ν : Measure (CompactPosterior J)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ g, Portable g → (∫ q,g q ∂μ) = ∫ q,g q ∂ν) : μ = ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have he := isClosed_eq (portable_integral_continuous μ) (portable_integral_continuous ν)
  exact (closure_minimal (s := (portableAlgebra J : Set C(CompactPosterior J,ℝ)))
    (fun g hg => h g hg) he) (ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints
      _ (portable_separates J) f.toContinuousMap)

#print axioms portable_ext
end Response.SATModel.ReverseReport
