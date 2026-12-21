module

public import TerminalDegreeUniformGridAssembly
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section

/-! A polynomial number of anchors and any additional polynomial
normalization are absorbed by the independent seed experiment. -/
namespace JSP960.TerminalDegreeAdaptive
open Filter
open scoped Topology
noncomputable section

theorem degree_uniform_seed_tail_power (a c s : ℝ) (ha : 0<a) (hc : 0<c) :
    Tendsto (fun n : ℕ => (n:ℝ)^s * Real.exp (-(c*(n:ℝ)^a))) atTop (𝓝 0) := by
  have hx : Tendsto (fun n : ℕ=>(n:ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have hu := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s/a) c hc).comp hx
  refine hu.congr (fun n=>?_ )
  simp only [Function.comp_apply,neg_mul]
  rw [←Real.rpow_mul (by positivity : 0≤(n:ℝ)),show a*(s/a)=s by field_simp]

theorem degree_uniform_mesh_error_elimination (c e b : ℝ) (m₀ : ℕ)
    (h : ∀ m≥m₀,b≤c+e/(m+1:ℝ)) :
    b≤c := by
  have hDen : Tendsto (fun m : ℕ=>(m:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun m=>by linarith : ∀ m : ℕ, (m:ℝ) ≤ (m:ℝ)+1)
      tendsto_natCast_atTop_atTop
  have hm : Tendsto (fun m : ℕ=>e*((m:ℝ)+1)⁻¹) atTop (𝓝 (e*0)) :=
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hDen)
  have hh : Tendsto (fun m : ℕ=>e/(m+1:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hm
  have hf : Tendsto (fun m : ℕ=>c+e/(m+1:ℝ)) atTop (𝓝 (c+0)) :=
    tendsto_const_nhds.add hh
  rw [add_zero] at hf
  exact ge_of_tendsto hf (eventually_atTop.mpr ⟨m₀,fun m hm=>h m hm⟩)

#print axioms degree_uniform_seed_tail_power
#print axioms degree_uniform_mesh_error_elimination
end
end JSP960.TerminalDegreeAdaptive
