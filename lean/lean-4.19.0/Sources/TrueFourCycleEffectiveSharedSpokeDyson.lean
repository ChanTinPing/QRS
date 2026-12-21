module

public import TrueFourCycleEffectiveSharedSpokeRectangle
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Matrix Set
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem effective_spoke_diagonal_entry_sum (d : I→ℝ) :
    effectiveEntryAbsSum (Matrix.diagonal d)=∑ i,|d i| := by
  unfold effectiveEntryAbsSum rowAbs
  simp [Matrix.diagonal_apply,abs_ite]

theorem effective_spoke_center_two_rims (R S : Matrix I I ℝ) (d : I→ℝ)
    {p q c : ℝ} (hp : 0≤p) (hq : 0≤q)
    (hR : ∀ i,columnAbs R i≤p) (hS : ∀ i,columnAbs S i≤q)
    (hD : ∀ i,|d i|≤c) :
    effectiveEntryAbsSum (R*Matrix.diagonal d*Sᵀ)≤(p*q)*((Fintype.card I : ℝ)*c) := by
  refine (effective_anchor_entry_sum_product R (Matrix.diagonal d) Sᵀ hp hR hS).trans ?_
  rw [effective_spoke_diagonal_entry_sum]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hp hq)
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hD i)

theorem effective_spoke_two_time_dyson (l r : Bool)
    (F G : ℝ→EffectiveEucEnd I) (C : ℝ×ℝ→Matrix I I ℝ)
    (hF : Continuous F) (hG : Continuous G) (hC : Continuous C)
    {a b t s U V p q M : ℝ} (ha : 0≤a) (hb : 0≤b) (hU : 0≤U) (hV : 0≤V)
    (hUF : ∀ z,‖F z‖≤U) (hVG : ∀ z,‖G z‖≤V)
    (hp : 0≤p) (hq : 0≤q) (hM : 0≤M)
    (hL : ∀ x∈Ioc 0 a,effectiveTwoMarginals (effectiveOrderedEvolution l x F t) p)
    (hR : ∀ y∈Ioc 0 b,effectiveTwoMarginals (effectiveOrderedEvolution r y G s) q)
    (hCore : ∀ z∈Ioc 0 a ×ˢ Ioc 0 b,
      effectiveEntryAbsSum (C z)≤M*Real.exp (min z.1 z.2)) :
    let A := fun z : ℝ×ℝ=>effectiveOperatorMatrix (effectiveOrderedEvolution l z.1 F t)
    let B := fun z : ℝ×ℝ=>(effectiveOperatorMatrix (effectiveOrderedEvolution r z.2 G s))ᵀ
    effectiveEntryAbsSum (effectiveEntryIntegral
      ((volume.restrict (Ioc 0 a)).prod (volume.restrict (Ioc 0 b)))
      (fun z=>A z*C z*B z)) ≤ (p*q)*M*min (b*Real.exp a) (a*Real.exp b) := by
  let A := fun z : ℝ×ℝ=>effectiveOperatorMatrix (effectiveOrderedEvolution l z.1 F t)
  let B := fun z : ℝ×ℝ=>(effectiveOperatorMatrix (effectiveOrderedEvolution r z.2 G s))ᵀ
  have hA : Continuous A :=
    (effective_ordered_marginal_matrix_continuous l F hF hU hUF t).comp continuous_fst
  have hB : Continuous B := by
    have h : Continuous (fun z : ℝ×ℝ=>effectiveOperatorMatrix (effectiveOrderedEvolution r z.2 G s)) :=
      (effective_ordered_marginal_matrix_continuous r G hG hV hVG s).comp continuous_snd
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_apply i).comp ((continuous_apply j).comp h)
  have hP : Continuous (fun z=>A z*C z*B z) := (hA.mul hC).mul hB
  have hInt (i j : I) : Integrable (fun z=>(A z*C z*B z) i j)
      ((volume.restrict (Ioc 0 a)).prod (volume.restrict (Ioc 0 b))) := by
    rw [Measure.prod_restrict]
    have hCont := (continuous_apply j).comp ((continuous_apply i).comp hP)
    apply (hCont.continuousOn.integrableOn_compact
      (μ:=volume.prod volume) (isCompact_Icc.prod isCompact_Icc)).mono_set
    exact Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  exact effective_signed_shared_spoke_rectangular_anchor A C B ha hb hp hq hM hInt
    (fun z hz=>⟨(hL z.1 hz.1).2,(hR z.2 hz.2).2,hCore z hz⟩)

#print axioms effective_spoke_center_two_rims
#print axioms effective_spoke_two_time_dyson
end
end JSP960.TrueFourCycle
