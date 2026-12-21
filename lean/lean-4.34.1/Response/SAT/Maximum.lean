module

public import Response.SAT.Moments
public import Mathlib.Analysis.Calculus.Deriv.Slope
@[expose] public section
open MeasureTheory Real Filter
open scoped Topology
noncomputable section
namespace Response.SAT

def Calibrated (ρ : ER.Law) (μ : ChannelLaw) :=
  ∀ g : ER.UnitInterval → ℝ, Continuous g →
    (∫ z, g z.1 ∂μ.toMeasure) = (∫ x, g x ∂ρ.toMeasure) ∧
    (∫ z, z.2.val * g z.1 ∂μ.toMeasure) = ∫ x, x.val * g x ∂ρ.toMeasure

def drift (μ ν : ChannelLaw) (i : ℕ × ℕ) :=
  mixed μ (i.1+2) i.2 * (mixed ν (i.1+2) i.2 - mixed μ (i.1+2) i.2)^2 /
    (((i.1:ℝ)+2)*(i.1+1))

theorem stationary {ρ : ER.Law} {μ ν : ChannelLaw} {D rate : ℝ} {f : ℝ → ℝ}
    (hm : Calibrated ρ μ) (hn : Calibrated ρ ν)
    (hp : ∀ s t, 0 < mixed μ (s+2) t)
    (hl : 0 < rate) (hd : HasSum (drift μ ν) D)
    (hf : HasDerivWithinAt f (4*rate*D) (Set.Ioi 0) 0)
    (hmax : ∀ x, 0 < x → x ≤ 1 → f x ≤ f 0) : μ = ν := by
  have hu : 4*rate*D ≤ 0 := by
    apply le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hf)
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1))]
      with x hx hx'
    have hx0 : 0 < x := hx
    rw [slope_def_field,sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax x hx0 (le_of_lt hx'))) hx0.le
  have hD : D ≤ 0 := nonpos_of_mul_nonpos_right hu (by positivity)
  have hg (i : ℕ × ℕ) : 0 ≤ drift μ ν i := by
    unfold drift
    have := hp i.1 i.2
    positivity
  apply mixed_ext
  intro s t
  have hc : Continuous (fun x : ER.UnitInterval => x.val^t) := by fun_prop
  have h1 := hm _ hc
  have h2 := hn _ hc
  match s with
  | 0 => simpa [mixed,mono] using h1.1.trans h2.1.symm
  | 1 => simpa [mixed,mono] using h1.2.trans h2.2.symm
  | a+2 =>
    have he : drift μ ν (a,t) ≤ 0 := by
      simpa using (sum_le_hasSum ({(a,t)} : Finset (ℕ × ℕ)) (fun i _ => hg i) hd).trans hD
    by_contra h
    have hs : 0 < (mixed ν (a+2) t - mixed μ (a+2) t)^2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm h))
    exact (not_lt_of_ge he) (div_pos (mul_pos (hp a t) hs) (by dsimp; positivity))
end Response.SAT
