import Response.ER.Kernel
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Algebra.MvPolynomial.Eval

/-! Comparison of genuine compact report distributions. The functions
need only separate points; prior and posterior coordinates can both be
included, without assuming a common prior value. -/
open scoped Classical BigOperators
open MeasureTheory Real Finset
noncomputable section
namespace Response.ERLower.QRSColour

variable {T J : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T]
  [MeasurableSpace T] [BorelSpace T] [TopologicalSpace.PseudoMetrizableSpace T]

def monomialRead (a : J → C(T,ℝ)) (j : J →₀ ℕ) (t : T) :=
  ∏ i∈j.support, a i t ^ j i

theorem compact_report_ext (μ ν : ProbabilityMeasure T) (a : J → C(T,ℝ))
    (hsep : ∀ ⦃x y : T⦄, x≠y → ∃ i, a i x≠a i y)
    (hm : ∀ j, (∫ t, monomialRead a j t ∂μ.toMeasure) =
               ∫ t, monomialRead a j t ∂ν.toMeasure) :
    μ=ν := by
  let A : Subalgebra ℝ C(T,ℝ) := (MvPolynomial.aeval a).range
  have Hsep : A.SeparatesPoints := by
    intro x y hn
    obtain ⟨i,hi⟩ := hsep hn
    refine ⟨a i,⟨a i,⟨MvPolynomial.X i,by simp⟩,rfl⟩,hi⟩
  have Hint (ρ : ProbabilityMeasure T) (f : C(T,ℝ)) : Integrable f ρ.toMeasure :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have Hpoly (p : MvPolynomial J ℝ) :
      (∫ t, (MvPolynomial.aeval a p) t ∂μ.toMeasure) =
       ∫ t, (MvPolynomial.aeval a p) t ∂ν.toMeasure := by
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add,ContinuousMap.add_apply,integral_add (Hint _ _) (Hint _ _),hp,hq]
    | monomial j r =>
      have hh (t : T) : (MvPolynomial.aeval a (MvPolynomial.monomial j r)) t =
          r * monomialRead a j t := by
        rw [MvPolynomial.aeval_monomial]
        simp [monomialRead,Finsupp.prod,ContinuousMap.prod_apply,ContinuousMap.pow_apply]
      simp only [hh,integral_const_mul,hm j]
  have HA (f : C(T,ℝ)) (h : f∈A) :
      (∫ t,f t ∂μ.toMeasure)=∫ t,f t ∂ν.toMeasure := by
    obtain ⟨p,rfl⟩ := h
    exact Hpoly p
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  change (∫ t,(f : C(T,ℝ)) t ∂μ.toMeasure)=∫ t,(f : C(T,ℝ)) t ∂ν.toMeasure
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨g,hfg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints A Hsep
    (f : C(T,ℝ)) (ε/2) (by positivity)
  have hfg' : ‖(f : C(T,ℝ))-(g : C(T,ℝ))‖<ε/2 := by rwa [norm_sub_rev]
  have approx (ρ : ProbabilityMeasure T) :
      |(∫ t,(f : C(T,ℝ)) t ∂ρ.toMeasure)-∫ t,(g : C(T,ℝ)) t ∂ρ.toMeasure|≤ε/2 := by
    rw [← integral_sub (Hint ρ f) (Hint ρ g)]
    apply abs_integral_le_integral_abs.trans
    apply (integral_mono ((Hint ρ f).sub (Hint ρ g)).abs (integrable_const (ε/2)) ?_).trans
    · simp
    · intro t
      simpa only [ContinuousMap.sub_apply,Pi.sub_apply,Real.norm_eq_abs] using
        (((f : C(T,ℝ))-(g : C(T,ℝ))).norm_coe_le_norm t).trans hfg'.le
  have h₁ := approx μ
  have h₂ := approx ν
  rw [HA g g.property] at h₁
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

end Response.ERLower.QRSColour

#print axioms Response.ERLower.QRSColour.compact_report_ext