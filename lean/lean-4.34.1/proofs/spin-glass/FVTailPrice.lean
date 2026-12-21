module

public import FVTailTilt
@[expose] public section

/-!
# Average cost of a finite window of independent couplings

When the field is restored, every edge costs at most its variance,
even if all the other edges have already been exposed.
-/
namespace FVTail
open MeasureTheory Real Covariance
open FVTerminal (iid withEdge_le)
noncomputable section

variable {S I : Type} [Fintype S] [Fintype I]
    {p : S → ℝ} {b : I → S → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

def potential (d : I → ℝ) (b : I → S → ℝ) (g : I → ℝ) (s : S) :=
  ∑ i, d i * g i * b i s

def restored (p : S → ℝ) (d : I → ℝ) (b : I → S → ℝ) (g : I → ℝ) :=
  law p (potential d b g) 1

def drift (p : S → ℝ) (d : I → ℝ) (b : I → S → ℝ) (i : I) (g : I → ℝ) :=
  d i * g i * (mean (restored p d b g) (b i) - mean p (b i))

def variances (ν : Measure ℝ) (d : I → ℝ) : ℝ :=
  ∑ i, d i ^ 2 * ∫ t, t ^ 2 ∂ν

theorem cost_eq (p : S → ℝ) (d : I → ℝ) (b : I → S → ℝ) (g : I → ℝ) :
    mean (restored p d b g) (potential d b g) - mean p (potential d b g) =
      ∑ i, drift p d b i g := by
  have he (q : S → ℝ) : mean q (potential d b g) = ∑ i, d i * g i * mean q (b i) := by
    simp only [mean, potential, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => by ring
  simp only [he, ← Finset.sum_sub_distrib, drift, mul_sub]

theorem drift_measurable (p : S → ℝ) (d : I → ℝ) (b : I → S → ℝ) (i : I) :
    Measurable (drift p d b i) := by
  unfold drift mean restored law Covariance.norm ray potential
  fun_prop

omit [IsProbabilityMeasure ν] in
theorem drift_integrable (hi : Integrable id ν)
    (hp : ∀ s, 0 ≤ p s) (ht : ∑ s, p s = 1) (hb : ∀ i s, |b i s| = 1)
    (d : I → ℝ) (i : I) {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω}
    {g : Ω → I → ℝ} (hg : Measurable g) (hgi : MeasurePreserving (fun x => g x i) ρ ν) :
    Integrable (fun x => drift p d b i (g x)) ρ := by
  have hx : Integrable (fun x => g x i) ρ := hgi.integrable_comp_of_integrable hi
  refine ((hx.const_mul (d i)).abs.mul_const 2).mono'
    ((drift_measurable p d b i).comp hg).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, drift, abs_mul]
  have hh : ∑ s, restored p d b (g x) s = 1 := law_total hp (ht.trans_ne one_ne_zero) _ _
  have hr : ∀ s, 0 ≤ restored p d b (g x) s := law_nonneg hp _ _
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact (abs_sub _ _).trans ((add_le_add (mean_bound hr hh (hb i))
    (mean_bound hp ht (hb i))).trans_eq (by norm_num))

theorem single [DecidableEq I] (hp : ∀ s, 0 ≤ p s) (ht : ∑ s, p s = 1)
    (hb : ∀ i s, |b i s| = 1) (d : I → ℝ) (i : I) (g : I → ℝ) (t : ℝ) :
    drift p d b i (Function.update g i t) ≤ d i^2 * t^2 +
      d i * t * (mean (restored p d b (Function.update g i 0)) (b i) - mean p (b i)) := by
  let E₀ := potential d b (Function.update g i 0)
  let w := ray p E₀ 1
  have hw : ∀ s, 0 ≤ w s := fun s => mul_nonneg (hp _) (exp_pos _).le
  have hn : ∑ s, w s ≠ 0 := (norm_pos hp (ht.trans_ne one_ne_zero) E₀ 1).ne'
  have he (u : ℝ) (s : S) : potential d b (Function.update g i u) s =
      E₀ s + d i * u * b i s := by
    unfold E₀ potential
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp
    · intro j _ hj
      simp only [Function.update_of_ne hj,sub_self]
  have hq (u : ℝ) : restored p d b (Function.update g i u) = law w (b i) (d i * u) := by
    have hh : ray p (potential d b (Function.update g i u)) 1 = ray w (b i) (d i*u) := by
      funext s
      simp only [ray,w,one_mul,he,exp_add,mul_assoc]
    unfold restored law Covariance.norm
    rw [hh]
  have hd := response hw hn (hb i) (d i*t)
  rw [drift, Function.update_self, hq, hq, mul_zero]
  have h := (le_abs_self ((d i*t)*(mean (law w (b i) (d i*t)) (b i) -
      mean (law w (b i) 0) (b i)))).trans (show _ ≤ |d i * t| * |d i * t| by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hd (abs_nonneg _))
  rw [← sq, sq_abs] at h
  linarith

theorem drift_bound [DecidableEq I] (hi : Integrable id ν) (hm : (∫ t, t ∂ν) = 0)
    (hv : Integrable (fun t => t^2) ν)
    (hp : ∀ s, 0 ≤ p s) (ht : ∑ s, p s = 1) (hb : ∀ i s, |b i s| = 1)
    (d : I → ℝ) (i : I) :
    (∫ g, drift p d b i g ∂iid ν I) ≤ d i^2 * ∫ t, t^2 ∂ν := by
  apply withEdge_le i (drift_integrable hi hp ht hb d i measurable_id
    (measurePreserving_eval (fun _ : I => ν) i))
  intro g
  let m := mean (restored p d b (Function.update g i 0)) (b i) - mean p (b i)
  have he : MeasurePreserving (fun t => Function.update g i t i) ν ν := by
    simp only [Function.update_self]
    exact MeasurePreserving.id ν
  have h₁ := drift_integrable hi hp ht hb d i (measurable_update g) he
  have h₂ : Integrable (fun t => d i*t*m) ν := (hi.const_mul _).mul_const _
  refine (integral_mono h₁ ((hv.const_mul _).add h₂) (single hp ht hb d i g)).trans_eq ?_
  change (∫ t, d i^2 * t^2 + d i*t*m ∂ν) = _
  rw [integral_add (hv.const_mul _) h₂, integral_const_mul, integral_mul_const,
    integral_const_mul,hm,mul_zero,zero_mul,add_zero]

end
end FVTail
