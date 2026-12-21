module

public import Response.SAT.Arm
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT

abbrev ChannelLaw := ProbabilityMeasure Input

def mono (s t : ℕ) (p : Input) := p.2.val ^ s * p.1.val ^ t
def mixed (μ : ChannelLaw) (s t : ℕ) := ∫ p, mono s t p ∂μ.toMeasure

variable {μ ν : ChannelLaw}

def agrees (μ ν : ChannelLaw) (f : C(Input,ℝ)) :=
  ∀ s t, (∫ p, f p * mono s t p ∂μ.toMeasure) =
    ∫ p, f p * mono s t p ∂ν.toMeasure

theorem integrable_factor (μ : ChannelLaw) (f : C(Input,ℝ)) (s t : ℕ) :
    Integrable (fun p => f p * mono s t p) μ.toMeasure :=
  (f.continuous.mul (show Continuous (mono s t) by unfold mono; fun_prop)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def tests (μ ν : ChannelLaw) : Subalgebra ℝ C(Input,ℝ) where
  carrier := {f | ∀ g, agrees μ ν g → agrees μ ν (f*g)}
  add_mem' := by
    intro f h hf hh g hg s t
    simp only [add_mul,add_apply]
    rw [integral_add (integrable_factor _ (f*g) s t) (integrable_factor _ (h*g) s t),
      integral_add (integrable_factor _ (f*g) s t) (integrable_factor _ (h*g) s t),
      hf g hg s t,hh g hg s t]
  mul_mem' := by
    intro f h hf hh g hg
    rw [mul_assoc]
    exact hf _ (hh _ hg)
  algebraMap_mem' := by
    intro r g hg s t
    have he (p : Input) : ((algebraMap ℝ C(Input,ℝ)) r) p = r := rfl
    simp only [mul_apply,he,
      mul_assoc,integral_const_mul,hg s t]
  one_mem' := by intro g hg; rwa [one_mul]
  zero_mem' := by intro g _ s t; simp

def first : C(Input,ℝ) := ⟨fun p => p.1.val,by fun_prop⟩
def second : C(Input,ℝ) := ⟨fun p => p.2.val,by fun_prop⟩

theorem tests_split (μ ν : ChannelLaw) : (tests μ ν).SeparatesPoints := by
  have hx : first ∈ tests μ ν := by
    intro f hf s t
    have he (p : Input) : (first*f) p * mono s t p = f p * mono s (t+1) p := by
      simp [first,mono,pow_succ]; ring
    simp only [he]
    exact hf s (t+1)
  have hy : second ∈ tests μ ν := by
    intro f hf s t
    have he (p : Input) : (second*f) p * mono s t p = f p * mono (s+1) t p := by
      simp [second,mono,pow_succ]; ring
    simp only [he]
    exact hf (s+1) t
  intro p q h
  by_cases h' : p.1.val = q.1.val
  · exact ⟨second,⟨second,hy,rfl⟩,fun e => h (Prod.ext (Subtype.ext h') (Subtype.ext e))⟩
  exact ⟨first,⟨first,hx,rfl⟩,h'⟩

theorem mixed_ext (h : ∀ s t, mixed μ s t = mixed ν s t) : μ = ν := by
  have hone : agrees μ ν 1 := by
    intro s t
    simpa only [one_apply,one_mul] using
      (show (∫ p, mono s t p ∂μ.toMeasure) = ∫ p, mono s t p ∂ν.toMeasure from h s t)
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨g,hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (tests μ ν) (tests_split μ ν) f f.continuous (ε/2) (by positivity)
  have approx (ρ : ChannelLaw) : |(∫ p, g.val p ∂ρ.toMeasure) - ∫ p, f p ∂ρ.toMeasure| ≤ ε/2 := by
    have hi := g.val.continuous.integrable_of_hasCompactSupport (μ := ρ.toMeasure)
      (HasCompactSupport.of_compactSpace _)
    have hj : Integrable (fun p => f p) ρ.toMeasure := f.continuous.integrable_of_hasCompactSupport (μ := ρ.toMeasure)
      (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hi hj]
    apply abs_integral_le_integral_abs.trans
    apply (integral_mono (hi.sub hj).abs (integrable_const (ε/2)) _).trans (by simp)
    intro p
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using (hg p).le
  have he : (∫ p, g.val p ∂μ.toMeasure) = ∫ p, g.val p ∂ν.toMeasure := by
    simpa [mono] using g.property 1 hone 0 0
  have h₁ := approx μ
  have h₂ := approx ν
  rw [he] at h₁
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith
end Response.SAT
