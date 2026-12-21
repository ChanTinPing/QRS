module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section
open Real Set
noncomputable section
namespace Response.SAT

namespace Reflection

abbrev unit := Set.Icc (0:ℝ) 1
def Mid (h : ℝ → ℝ) :=
  ∀ s ∈ unit, ∀ t ∈ unit, 2*h ((s+t)/2) ≤ h s+h t

def Gram (H : ℝ → ℝ) :=
  ∀ s ∈ unit, ∀ t ∈ unit, ∀ a b : ℝ,
    2*a*b*H ((s+t)/2) ≤ a^2*H s+b^2*H t

variable {h H : ℝ → ℝ}

theorem Gram.tilt (hg : Gram H) (k : ℝ) : Mid (fun t => exp (-k*t)*H t) := by
  intro s hs t ht
  have he := hg s hs t ht (exp (-k*s/2)) (exp (-k*t/2))
  rw [mul_assoc (2:ℝ) (exp _) (exp _),← exp_add,sq,sq,← exp_add,← exp_add] at he
  rw [show -k*s/2+ -k*t/2 = -k*((s+t)/2) by ring,
      show -k*s/2+ -k*s/2 = -k*s by ring,show -k*t/2+ -k*t/2 = -k*t by ring] at he
  linarith

theorem Mid.chord (hm : Mid h) (hc : ContinuousOn h unit)
    {t : ℝ} (ht : t ∈ unit) {r : ℝ} (hr : r ∈ Icc 0 t) :
    t*(h r - h 0) ≤ r*(h t - h 0) := by
  let f := fun x => t*(h x-h 0)-x*(h t-h 0)
  have hs : Icc 0 t ⊆ unit := Icc_subset_Icc_right ht.2
  have hf : ContinuousOn f (Icc 0 t) :=
    (continuousOn_const.mul ((hc.mono hs).sub continuousOn_const)).sub
      (continuousOn_id.mul continuousOn_const)
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨r,hr⟩ hf
  have hx' : f x ≤ 0 := by
    obtain ⟨hl,hu⟩ := hx
    by_cases h : 2*x ≤ t
    · have hy : 2*x ∈ Icc 0 t := ⟨by linarith,h⟩
      have hh := hm 0 (by simp [unit]) (2*x) (hs hy)
      rw [show (0+2*x)/2=x by ring] at hh
      have he := hmax hy
      change f (2*x) ≤ f x at he
      unfold f at he ⊢
      linarith only [he,mul_le_mul_of_nonneg_left hh ht.1]
    have hy : 2*x-t ∈ Icc 0 t := ⟨by linarith,by linarith⟩
    have hh := hm t ht (2*x-t) (hs hy)
    rw [show (t+(2*x-t))/2=x by ring] at hh
    have he := hmax hy
    change f (2*x-t) ≤ f x at he
    unfold f at he ⊢
    linarith only [he,mul_le_mul_of_nonneg_left hh ht.1]
  exact sub_nonpos.mp ((hmax hr).trans hx')

theorem Mid.weighted (hm : Mid h) (hc : ContinuousOn h unit)
    {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) {t : ℝ} (ht : t ∈ unit) :
    (r-t)*h t ≤ (r-t)*(h 0+(h r-h 0)/r*t) := by
  rcases le_total t r with h'|h'
  · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h')
    have he := hm.chord hc ⟨hr.1.le,hr.2⟩ ⟨ht.1,h'⟩
    have := hr.1
    field_simp
    linarith
  apply mul_le_mul_of_nonpos_left _ (sub_nonpos.mpr h')
  have he := hm.chord hc ht ⟨hr.1.le,h'⟩
  have := hr.1
  field_simp
  linarith
end Reflection
end Response.SAT
