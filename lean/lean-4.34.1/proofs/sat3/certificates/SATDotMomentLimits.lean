module

public import SATDotMomentApprox
public import SATDotMomentPositive
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section

/-! Take the finite-feature tangent to the physical SAT product reports.
The two posterior copies may contain hard reports at p=1. -/
noncomputable section
namespace Response.SATSign.DotMoment
open Real Finset MeasureTheory Filter
open Response.SAT
open Response.ER (UnitInterval Law)
open scoped BigOperators Topology

def approxRead (n : ℕ) (u : Input) :=
  (softIter (1-u.2.val) n)^2/2 * (∑ r ∈ range n,(softIter (1-u.1.val) n)^r)

def exactRead (u : Input) :=
  (1-√u.2.val)^2*rootPrice u.1

@[fun_prop] theorem soft_cont (n : ℕ) : Continuous (fun z : ℝ => softIter z n) := by
  induction n with
  | zero => simpa only [softIter] using (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))
  | succ n ih =>
    simp only [softIter]
    fun_prop

theorem approx_cont (n : ℕ) : Continuous (approxRead n) := by
  unfold approxRead
  fun_prop

theorem approxRead_limit (u : Input) (hu : 0 < u.1.val) :
    Tendsto (fun n => approxRead n u) atTop (𝓝 (exactRead u)) := by
  have h1 : 1-u.1.val ∈ Set.Ico (0:ℝ) 1 := ⟨sub_nonneg.mpr u.1.property.2, by linarith⟩
  have h2 : 1-u.2.val ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr u.2.property.2, by linarith [u.2.property.1]⟩
  have h := (((softIter_limit h2).pow 2).div_const 2).mul (softGeometric_limit h1)
  have hE : (softRoot (1-u.2.val))^2/2*(√(1-(1-u.1.val)))⁻¹ = exactRead u := by
    unfold exactRead softRoot rootPrice
    simp only [sub_sub_cancel,mul_inv,div_eq_mul_inv]
    ring
  rw [← hE]
  exact h

theorem approxRead_bound (n : ℕ) (u : Input) (hu : 0 < u.1.val) :
    ‖approxRead n u‖ ≤ rootPrice u.1 := by
  have h1 : 1-u.1.val ∈ Set.Ico (0:ℝ) 1 := ⟨sub_nonneg.mpr u.1.property.2, by linarith⟩
  have h2 : 1-u.2.val ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr u.2.property.2, by linarith [u.2.property.1]⟩
  have h3 := (softIter_bdd ⟨h1.1,h1.2.le⟩ n).1
  have h4 := (softIter_bdd h2 n).2.trans (softRoot_nn h2).2
  have h5 := sum_nonneg (s := range n) fun k _ => pow_nonneg h3 k
  have h6 := pow_le_one₀ (softIter_bdd h2 n).1 h4 (n:=2)
  unfold approxRead
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hh := softGeometric_le h1 n
  rw [sub_sub_cancel] at hh
  have h := mul_le_mul (show (softIter (1-u.2.val) n)^2/2 ≤ 1/2 by linarith)
    hh h5 (by norm_num : (0:ℝ) ≤ 1/2)
  simpa [rootPrice,mul_inv,one_div,mul_comm,mul_left_comm,mul_assoc] using h

theorem approx_map (u v : Input) (n : ℕ) :
    approxRead n (pairWith avoid (u,v)) = kernelApprox n u v := by
  unfold approxRead kernelApprox
  simp [pairWith,avoid,stay]

theorem exact_map (u v : Input) :
    exactRead (pairWith avoid (u,v)) = kernel u v := rfl

theorem exactRead_bound (u : Input) :
    ‖exactRead u‖ ≤ rootPrice u.1 := by
  have hu : 0 ≤ 1-√u.2.val := sub_nonneg.mpr (sqrt_le_one.mpr u.2.property.2)
  have h₁ : (1-√u.2.val)^2 ≤ 1 :=
    pow_le_one₀ hu (sub_le_self _ (sqrt_nonneg _))
  unfold exactRead
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (root_nonneg _))]
  exact mul_le_of_le_one_left (root_nonneg _) h₁

theorem kernel_diagonal_limit {ν : ChannelLaw} {ρ : Law}
    (hr : Regular ρ) (hcal : Calibrated ρ ν) :
    Tendsto (fun n => ∫ z : Input × Input, kernelApprox n z.1 z.2 ∂coupled ν ν)
      atTop (𝓝 (gramDiagonal ν)) := by
  let C := pairLaw ν
  have hcal' : Calibrated (sourceLaw ρ) C := hcal.push hcal avoid_cont avoid_affine
  have hp : ∀ᵐ u ∂C.toMeasure, 0 < u.1.val :=
    (hcal'.safe hr.avoid_safe).1
  have hI : Integrable (fun u : Input => rootPrice u.1) C.toMeasure := by
    apply (integrable_map_measure root_meas.aestronglyMeasurable measurable_fst.aemeasurable).mp
    rw [hcal'.fst]
    exact root_integrable hr
  have hbound (n : ℕ) : ∀ᵐ u ∂C.toMeasure, ‖approxRead n u‖ ≤ rootPrice u.1 :=
    hp.mono (fun u h => approxRead_bound n u h)
  have hlim : ∀ᵐ u ∂C.toMeasure, Tendsto (fun n => approxRead n u) atTop (𝓝 (exactRead u)) :=
    hp.mono approxRead_limit
  have hh := tendsto_integral_of_dominated_convergence (fun u : Input => rootPrice u.1)
    (fun n => (approx_cont n).aestronglyMeasurable) hI hbound hlim
  have hm (n : ℕ) : (∫ u, approxRead n u ∂C.toMeasure) =
      ∫ z : Input × Input, kernelApprox n z.1 z.2 ∂coupled ν ν := by
    change (∫ u, approxRead n u ∂(coupled ν ν).map (pairWith avoid)) = _
    rw [integral_map_of_stronglyMeasurable (pair_cont avoid_cont).measurable
      (approx_cont n).stronglyMeasurable]
    exact integral_congr_ae (.of_forall fun z => approx_map z.1 z.2 n)
  have he : (∫ u, exactRead u ∂C.toMeasure) = gramDiagonal ν := rfl
  simpa only [hm,he] using hh

theorem fixed_probe_price {v : Input} (hv : v.1.val < 1) (u : Input) :
    rootPrice (avoid u.1 v.1) ≤ (2*√(1-v.1.val))⁻¹ := by
  have hh : u.1.val*v.1.val ≤ v.1.val := mul_le_of_le_one_left v.1.property.1 u.1.property.2
  unfold rootPrice
  refine inv_anti₀ (mul_pos (by norm_num) (sqrt_pos.mpr (sub_pos.mpr hv))) ?_
  apply mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) (by norm_num)
  change 1-v.1.val ≤ 1-u.1.val*v.1.val
  linarith only [hh]

theorem probe_integral_limit (ν : ChannelLaw) {v : Input} (hv : v.1.val < 1) :
    Tendsto (fun n => ∫ u, kernelApprox n u v ∂ν.toMeasure) atTop
      (𝓝 (∫ u, kernel u v ∂ν.toMeasure)) := by
  have hpos (u : Input) : 0 < (avoid u.1 v.1).val := by
    change 0 < 1-u.1.val*v.1.val
    linarith only [hv,mul_le_of_le_one_left v.1.property.1 u.1.property.2]
  have hc : Continuous fun u : Input => pairWith avoid (u,v) :=
    (pair_cont avoid_cont).comp (continuous_id.prodMk continuous_const)
  have he n : (fun u : Input => kernelApprox n u v) = fun u => approxRead n (pairWith avoid (u,v)) :=
    funext (fun u => (approx_map u v n).symm)
  have hm (n : ℕ) : AEStronglyMeasurable (fun u => kernelApprox n u v) ν.toMeasure := by
    rw [he n]
    exact ((approx_cont n).comp hc).aestronglyMeasurable
  apply tendsto_integral_of_dominated_convergence (fun _ : Input => (2*√(1-v.1.val))⁻¹) hm
    (integrable_const _)
  · intro n
    exact .of_forall fun u =>
      (show ‖kernelApprox n u v‖ ≤ rootPrice (avoid u.1 v.1) from by
        rw [← approx_map]
        exact approxRead_bound n _ (hpos u)).trans (fixed_probe_price hv u)
  · exact .of_forall fun u => by
      simpa only [approx_map,exact_map] using approxRead_limit (pairWith avoid (u,v)) (hpos u)

variable {J : Type} [Fintype J]

set_option maxHeartbeats 1000000 in
theorem kernel_integrable_probe (ν : ChannelLaw) {v : Input} (hv : v.1.val < 1) :
    Integrable (fun u => kernel u v) ν.toMeasure := by
  have hm : Measurable (fun u => kernel u v) := by
    change Measurable ((fun z : Input × Input => kernel z.1 z.2) ∘ (fun u : Input => (u,v))); exact kernel_meas.comp (measurable_id.prodMk measurable_const)
  apply (integrable_const (μ := ν.toMeasure) ((2*√(1-v.1.val))⁻¹)).mono'
    hm.aestronglyMeasurable
  exact .of_forall fun u => (show ‖kernel u v‖ ≤ rootPrice (avoid u.1 v.1) from by
    rw [← exact_map u v]
    exact exactRead_bound (pairWith avoid (u,v))).trans (fixed_probe_price hv u)

theorem kernel_true_gram {ν : ChannelLaw} {ρ : Law}
    (hr : Regular ρ) (hcal : Calibrated ρ ν)
    (atom : J → Input) (mass : J → ℝ) (ha : ∀ j, (atom j).1.val < 1) :
    2*(∫ u, atomMoment atom mass (kernel u) ∂ν.toMeasure) ≤ gramDiagonal ν +
      atomMoment atom mass (fun u => atomMoment atom mass (kernel u)) := by
  have hA (n : ℕ) :
      2*(∫ u, atomMoment atom mass (kernelApprox n u) ∂ν.toMeasure) ≤
        (∫ z : Input × Input,kernelApprox n z.1 z.2 ∂coupled ν ν) +
          atomMoment atom mass (fun u => atomMoment atom mass (kernelApprox n u)) := by
    obtain ⟨I,hI,f,hf⟩ := kernelApprox_finite n
    let _ : Fintype I := hI
    have he : kernelApprox n = finiteKernel f :=
      funext (fun u => funext (fun v => hf u v))
    rw [he]
    exact finite_support_tangent ν f atom mass
  have hI (n : ℕ) (j : J) : Integrable (fun u => kernelApprox n u (atom j)) ν.toMeasure := by
    have hc : Continuous (fun u : Input => pairWith avoid (u,atom j)) :=
      (pair_cont avoid_cont).comp (continuous_id.prodMk continuous_const)
    simp_rw [← approx_map]
    exact compact_int ((approx_cont n).comp hc)
  have he n : (∫ u, atomMoment atom mass (kernelApprox n u) ∂ν.toMeasure) =
      ∑ j, mass j * ∫ u, kernelApprox n u (atom j) ∂ν.toMeasure := by
    unfold atomMoment
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
    · intro j _
      exact (hI n j).const_mul (mass j)
  have hg : (∫ u, atomMoment atom mass (kernel u) ∂ν.toMeasure) =
      ∑ j, mass j * ∫ u, kernel u (atom j) ∂ν.toMeasure := by
    unfold atomMoment
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
    · intro j _
      exact (kernel_integrable_probe ν (ha j)).const_mul (mass j)
  have hC := tendsto_finsetSum (s := Finset.univ) fun j _ =>
    (probe_integral_limit ν (ha j)).const_mul (mass j)
  simp_rw [← he, ← hg] at hC
  have hT : Tendsto (fun n => atomMoment atom mass (fun u => atomMoment atom mass (kernelApprox n u)))
      atTop (𝓝 (atomMoment atom mass (fun u => atomMoment atom mass (kernel u)))) := by
    unfold atomMoment
    apply tendsto_finsetSum
    intro i _
    apply Tendsto.const_mul
    apply tendsto_finsetSum
    intro j _
    apply Tendsto.const_mul
    have hv : 0 < (avoid (atom i).1 (atom j).1).val := by
      change 0 < 1-(atom i).1.val*(atom j).1.val
      linarith only [ha j,mul_le_of_le_one_left (atom j).1.property.1 (atom i).1.property.2]
    simpa only [approx_map,exact_map] using approxRead_limit (pairWith avoid (atom i,atom j)) hv
  exact le_of_tendsto_of_tendsto (hC.const_mul 2) ((kernel_diagonal_limit hr hcal).add hT)
    (.of_forall hA)

#print axioms kernel_true_gram
#print axioms kernel_diagonal_limit
#print axioms probe_integral_limit
end Response.SATSign.DotMoment
