module

public import FVGibbsWitness
public import FVGibbsCode
@[expose] public section

/-!
# A fixed single-site cylinder for every site

For arbitrary centered disorder with finite positive variance the
absolute discrepancy on each specified one-site event has positive
limsup almost surely. All statements hold on a common sample set.
-/

namespace FVGibbs
open MeasureTheory Filter FVExterior BoundaryGap
open InfiniteExterior (Ω)
open scoped Topology
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {β σ : ℝ} {j : Selection}

/-- Literal extension of the internal spin configuration by negative
spins on both sides. -/
def extendMinus {L : ℕ} (z : ℤ) (x : SpinChain.Spin L) : Config :=
  fun i => if z ≤ i then if h : (i-z).toNat < L then x ⟨(i-z).toNat,h⟩ else false else false

theorem turn_extend {L : ℕ} (z : ℤ) (x : SpinChain.Spin L) :
    turn (extend z (ChainBoundary.flip L x)) = extendMinus z x := by
  funext i
  unfold turn extend extendMinus
  split_ifs <;> simp [ChainBoundary.flip]

/-- The reversed finite law uses the same internal couplings as the
positive exterior and changes precisely the signs of the boundary fields. -/
theorem real_minus (β σ : ℝ) (j : Selection) (n : ℕ) (ω : Ω)
    {A : Set Config} (hA : MeasurableSet A) :
    (reverse (plus β σ j n ω) : Measure Config).real A =
      ∑ x, ChainBoundary.law β σ (fun _ => -1) (project (size n) (left j n) σ ω) x *
        A.indicator (fun _ => (1:ℝ)) (extendMinus (left j n) x) := by
  have he : (reverse (plus β σ j n ω) : Measure Config).real A =
      (plus β σ j n ω : Measure Config).real (turn ⁻¹' A) := by
    rw [reverse,measureReal_def,ProbabilityMeasure.map_apply' _ continuous_turn.measurable.aemeasurable hA]
    rfl
  rw [he,real_plus _ _ _ _ _ (hA.preimage continuous_turn.measurable),
    ← Equiv.sum_comp (ChainBoundary.flip (size n))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mass,ChainBoundary.flip_law]
  have he' (s : Config) : (turn ⁻¹' A).indicator (fun _ => (1:ℝ)) s =
      A.indicator (fun _ => (1:ℝ)) (turn s) := by
    by_cases h : turn s ∈ A
    · rw [Set.indicator_of_mem (show s ∈ turn ⁻¹' A from h),Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem (show s ∉ turn ⁻¹' A from h),Set.indicator_of_notMem h]
  rw [he',turn_extend]
  rfl

def up (i : ℤ) : Set Config := {s | s i = true}

theorem measurable_up (i : ℤ) : MeasurableSet (up i) :=
  (measurable_pi_apply i) (measurableSet_singleton _)

def cylinderGap (p : State) (i : ℤ) : ℝ :=
  (p : Measure Config).real (up i) - (reverse p : Measure Config).real (up i)

theorem cylinderGap_eq (p : State) (i : ℤ) : cylinderGap p i = code p [i] := by
  have hs := measurable_up i
  have ht := hs.preimage continuous_turn.measurable
  have hw (s : Config) : word s [i] = (up i).indicator (fun _ => (1:ℝ)) s -
      (turn ⁻¹' up i).indicator (fun _ => (1:ℝ)) s := by
    cases h : s i <;> simp [word,up,spin,turn,h]
  rw [cylinderGap,reverse,measureReal_def,measureReal_def,ProbabilityMeasure.map_apply' _
    continuous_turn.measurable.aemeasurable hs,code]
  simp only [hw]
  rw [integral_sub ((integrable_const _).indicator hs) ((integrable_const _).indicator ht),
    integral_indicator hs, integral_indicator ht,setIntegral_const,setIntegral_const]
  simp only [measureReal_def,smul_eq_mul,mul_one]

private theorem positive_abs {f : ℕ → ℝ} (hb : ∀ n, |f n| ≤ 1)
    (hn : ¬ Tendsto f atTop (𝓝 0)) : 0 < limsup (fun n => |f n|) atTop := by
  have hu : IsBoundedUnder (· ≤ ·) atTop (fun n => |f n|) :=
    ⟨1,eventually_map.mpr (Eventually.of_forall hb)⟩
  have hl : IsBoundedUnder (· ≥ ·) atTop (fun n => |f n|) :=
    ⟨0,eventually_map.mpr (Eventually.of_forall fun _ => abs_nonneg _)⟩
  by_contra! h
  exact hn ((tendsto_zero_iff_abs_tendsto_zero _).mpr
    (tendsto_of_le_liminf_of_limsup_le
      (le_liminf_of_le hu.isCoboundedUnder_ge (Eventually.of_forall fun _ => abs_nonneg _))
      h hu hl))

theorem absolute_sites (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0)
    (hv : 0 < ∫ x, x^2 ∂ν) (hb : 0 < β) (h : Witness ν σ β j) :
    ∀ᵐ ω ∂μ ν, ∀ i : ℤ,
      0 < limsup (fun n => |code (plus β σ j n ω) [i]|) atTop := by
  filter_upwards [FVChaos.all_sites hi hm hv hb h.middle h.failure] with ω hω
  intro i
  refine positive_abs (fun n => code_bound _ _) ?_
  simp only [code_plus]
  exact hω i

theorem single_cylinders (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0)
    (hv : 0 < ∫ x, x^2 ∂ν) (hb : 0 < β) (h : Witness ν σ β j) :
    ∀ᵐ ω ∂μ ν, ∀ i : ℤ,
      0 < limsup (fun n => |cylinderGap (plus β σ j n ω) i|) atTop ∧
      ¬ Tendsto (fun n => cylinderGap (plus β σ j n ω) i) atTop (𝓝 0) := by
  filter_upwards [absolute_sites hi hm hv hb h, FVChaos.all_sites hi hm hv hb h.middle h.failure]
    with ω ha hn
  intro i
  simp only [cylinderGap_eq]
  exact ⟨ha i,by simp only [code_plus]; exact hn i⟩

end
end FVGibbs
