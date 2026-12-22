module

-- Unverified source: no absolute-continuity assumptions on the error density.
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Ring
@[expose] public section

/-! A continuous-history integrating factor. The source enters as an
upper bound on its cumulative integral, not as a pointwise constant
bound on its instantaneous value. -/
namespace JSP960.TrueFourCycle
open MeasureTheory Set intervalIntegral
open scoped Interval Topology
noncomputable section

theorem raw_proxy_volterra_factor (y k : ℝ→ℝ) (hy : Continuous y) (hk : Continuous k)
    {u B : ℝ} (hu : 0≤u) (hk0 : ∀ s∈Icc (0:ℝ) u,0≤k s)
    (hV : ∀ s∈Icc (0:ℝ) u, y s≤B+∫ t in (0:ℝ)..s,k t*y t) :
    y u≤B*Real.exp (∫ s in (0:ℝ)..u,k s) := by
  let K (s : ℝ) := ∫ t in (0:ℝ)..s,k t
  let Z (s : ℝ) := B+∫ t in (0:ℝ)..s,k t*y t
  let P (s : ℝ) := Real.exp (-K s)*Z s
  have hK (s : ℝ) : HasDerivAt K (k s) s :=
    intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable 0 s)
      hk.aestronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt
  have hZ (s : ℝ) : HasDerivAt Z (k s*y s) s :=
    (intervalIntegral.integral_hasDerivAt_right ((hk.mul hy).intervalIntegrable 0 s)
      (hk.mul hy).aestronglyMeasurable.stronglyMeasurableAtFilter
      (hk.mul hy).continuousAt).const_add B
  have hP (s : ℝ) :
      HasDerivAt P (Real.exp (-K s)*(k s*(y s-Z s))) s := by
    have hNegK : HasDerivAt (fun x => -K x) (-k s) s := (hK s).neg
    convert hNegK.exp.mul (hZ s) using 1
    ring
  have hAnti : AntitoneOn P (Icc (0:ℝ) u) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      ((continuous_iff_continuousAt.mpr (fun s=>(hP s).continuousAt)).continuousOn)
      (fun s _=>(hP s).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [(hP s).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
      (mul_nonpos_of_nonneg_of_nonpos (hk0 s (interior_subset hs))
        (sub_nonpos.mpr (hV s (interior_subset hs))))
  have hEnd : P u≤P 0 := hAnti ⟨le_rfl,hu⟩ ⟨hu,le_rfl⟩ hu
  have hZero : P 0=B := by simp [P,K,Z]
  rw [hZero] at hEnd
  have hBound : Z u / Real.exp (K u) ≤ B := by
    simpa only [P,Real.exp_neg,div_eq_inv_mul] using hEnd
  exact (hV u ⟨hu,le_rfl⟩).trans ((div_le_iff₀ (Real.exp_pos _)).mp hBound)

#print axioms raw_proxy_volterra_factor
end
end JSP960.TrueFourCycle
