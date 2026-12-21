module

public import Response.Regular.DotOutsidePrice
public import Response.ER.Schur
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section

/-! Select the reserve fraction and a dyadic fractional power in the right
order. Only the signed occupancy rate is an input. -/

open Filter Real
open scoped Topology
noncomputable section
namespace Response.Regular.DotOuter

def dummyWeight (q γ : ℝ) := (1+q^γ)/2

def reserveRate (z a q d δ γ : ℝ) :=
  log z - δ*d*log a - (1-δ)*d*(log (dummyWeight q γ)/γ)

theorem choose_reserve_and_power {z a q d : ℝ} (hq : 0 < q)
    (hneg : log z - d/2 * log q < 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧
      ∃ m : ℕ, reserveRate z a q d δ (Response.ER.alpha m) < 0 ∧
        2*(1/(1+q^(Response.ER.alpha m)))-1 < δ^2/4 ∧
        -log (dummyWeight q (Response.ER.alpha m)) < δ^2/16 := by
  let rate : ℝ → ℝ := fun δ => log z - δ*d*log a - (1-δ)*d*(log q/2)
  have r0 : rate 0 < 0 := by dsimp [rate]; nlinarith
  have ct : Continuous rate := by unfold rate; fun_prop
  have hb : ∀ᶠ δ : ℝ in 𝓝[>] 0, rate δ < 0 ∧ δ < 1/2 := by
    have H := (ct.continuousAt.tendsto.eventually (gt_mem_nhds r0)).and
      (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
    exact H.filter_mono nhdsWithin_le_nhds
  have hc : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, ⟨hδ,hr⟩, hp⟩ := (hb.and hc).exists
  refine ⟨δ,hp,hr,?_⟩
  let γ := Response.ER.alpha
  have gamma0 : Tendsto γ atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)
  have punct : Tendsto γ atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨gamma0,Eventually.of_forall fun i => (Response.ER.alpha_pos i).ne'⟩
  have rhit := (dummy_price_tendsto hq).comp punct
  have rateLim : Tendsto (fun i => reserveRate z a q d δ (γ i)) atTop (𝓝 (rate δ)) := by
    unfold rate reserveRate dummyWeight
    exact tendsto_const_nhds.sub (rhit.const_mul _)
  have pow0 : Tendsto (fun i => q^(γ i)) atTop (𝓝 1) := by
    have C : Continuous (fun x : ℝ => q^x) := by
      simp only [rpow_def_of_pos hq]
      fun_prop
    simpa [Function.comp_def] using C.continuousAt.tendsto.comp gamma0
  have tiltLim : Tendsto (fun i => 2*(1/(1+q^(γ i)))-1) atTop (𝓝 0) := by
    have hOne : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have H := ((hOne.div (pow0.const_add 1) (by norm_num : (1:ℝ)+1≠0)).const_mul 2).sub_const 1
    norm_num at H
    simpa only [one_div] using H
  have priceLim : Tendsto (fun i => -log (dummyWeight q (γ i))) atTop (𝓝 0) := by
    have H := (pow0.const_add 1).div_const 2
    have L := (H.log (by norm_num : ((1:ℝ)+1)/2≠0)).neg
    norm_num at L
    exact L
  exact ((rateLim.eventually (gt_mem_nhds hδ)).and
    ((tiltLim.eventually (gt_mem_nhds (show 0<δ^2/4 by positivity))).and
      (priceLim.eventually (gt_mem_nhds (show 0<δ^2/16 by positivity))))).exists

#print axioms choose_reserve_and_power
end Response.Regular.DotOuter
