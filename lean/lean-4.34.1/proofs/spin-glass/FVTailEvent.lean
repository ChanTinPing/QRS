module

public import FVTailMax
@[expose] public section

/-!
# Maximal bound under the restored Gibbs law

An event can use the signs of a spin chosen after restoring the field.
We expose the actual couplings once, for all replicas of the event.
-/
namespace FVTail
open MeasureTheory Real Covariance
open FVTerminal (iid)
noncomputable section

variable {S I : Type} [Fintype S] [Fintype I]
    {p : S → ℝ} {b : I → S → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

def flag (t : I → ℕ) (d : I → ℝ) (b : I → S → ℝ) (ε : ℝ) (g : I → ℝ) (s : S) :=
  (hit t (fun i => d i * b i s) ε).indicator (fun _ => (1:ℝ)) g

def chance (p : S → ℝ) (t : I → ℕ) (d : I → ℝ) (b : I → S → ℝ) (ε : ℝ) (g : I → ℝ) :=
  mean (restored p d b g) (flag t d b ε g)

omit [Fintype S] in
theorem measurable_flag (t : I → ℕ) (d : I → ℝ) (b : I → S → ℝ) (ε : ℝ) (s : S) :
    Measurable (fun g => flag t d b ε g s) :=
  measurable_const.indicator (measurable_hit _ _ _)

omit [Fintype S] in
theorem flag_range (t : I → ℕ) (d : I → ℝ) (b : I → S → ℝ) (ε : ℝ) (g : I → ℝ) (s : S) :
    0 ≤ flag t d b ε g s ∧ flag t d b ε g s ≤ 1 := by
  unfold flag Set.indicator
  split <;> simp

theorem chance_range (hp : ∀ s, 0 ≤ p s) (ht : ∑ s, p s = 1)
    (t : I → ℕ) (d : I → ℝ) (b : I → S → ℝ) (ε : ℝ) (g : I → ℝ) :
    0 ≤ chance p t d b ε g ∧ chance p t d b ε g ≤ 1 := by
  have hh : ∑ s, restored p d b g s = 1 := law_total hp (ht.trans_ne one_ne_zero) _ _
  have hr : ∀ s, 0 ≤ restored p d b g s := law_nonneg hp _ _
  exact ⟨Finset.sum_nonneg (fun s _ => mul_nonneg (hr s) (flag_range t d b ε g s).1),
    (Finset.sum_le_sum fun s _ => mul_le_of_le_one_right (hr s) (flag_range t d b ε g s).2).trans_eq hh⟩

theorem chance_int {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} [IsFiniteMeasure ρ]
    {p : Ω → S → ℝ} {g : Ω → I → ℝ} (hm : ∀ s, Measurable (fun ω => p ω s)) (hg : Measurable g)
    (hp : ∀ ω s, 0 ≤ p ω s) (ht : ∀ ω, ∑ s, p ω s = 1)
    (t : I → ℕ) (d : I → ℝ) (b : I → S → ℝ) (ε : ℝ) :
    Integrable (fun ω => chance (p ω) t d b ε (g ω)) ρ := by
  refine .of_bound ?_ 1 (ae_of_all _ (fun ω => ?_))
  · apply Measurable.aestronglyMeasurable
    unfold chance mean
    have hrestored (s : S) : Measurable (fun ω => restored (p ω) d b (g ω) s) := by
      unfold restored law Covariance.norm ray potential
      fun_prop
    exact Finset.measurable_fun_sum _ (fun s _ => (hrestored s).mul
      ((measurable_flag t d b ε s).comp hg))
  · have h := chance_range (hp ω) (ht ω) t d b ε (g ω)
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2

private theorem riskBase (hm : (∫ x, x ∂ν) = 0)
    (hv : Integrable (fun x => x^2) ν)
    (hp : ∀ s, 0 ≤ p s) (ht : ∑ s, p s = 1) (hb : ∀ i s, |b i s| = 1)
    (t : I → ℕ) (d : I → ℝ) {ε W : ℝ} (he : 0 < ε)
    (hV : variances ν d ≤ W) :
    Integrable (fun g => mean p (flag t d b ε g)) (iid ν I) ∧
      (∫ g, mean p (flag t d b ε g) ∂iid ν I) ≤ W / ε^2 := by
  classical
  let P := iid ν I
  let F (s : S) (g : I → ℝ) := flag t d b ε g s
  have hf (s : S) : Integrable (F s) P :=
    (integrable_const _).indicator (measurable_hit _ _ _)
  have h₁ (s : S) : (∫ g, F s g ∂P) ≤ W / ε^2 := by
    refine (maximal (ν := ν) t (fun i => d i * b i s) ε hm hv he).trans ?_
    have heq : variances ν (fun i => d i * b i s) = variances ν d := by
      simp only [variances,mul_pow,← sq_abs (b _ s),hb,one_pow,mul_one]
    rw [heq]
    gcongr
  let A := fun g => mean p (flag t d b ε g)
  have ha : Integrable A P := integrable_finsetSum _ (fun s _ => (hf s).const_mul (p s))
  have h₂ : (∫ g, A g ∂P) ≤ W / ε^2 := by
    change (∫ g, ∑ s, p s * F s g ∂P) ≤ _
    rw [integral_finsetSum _ (fun s _ => (hf s).const_mul _)]
    simp_rw [integral_const_mul]
    exact (Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h₁ s) (hp s)).trans_eq
      (by rw [← Finset.sum_mul,ht,one_mul])
  exact ⟨ha, h₂⟩

private theorem riskDrift (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0)
    (hv : Integrable (fun x => x^2) ν)
    (hp : ∀ s, 0 ≤ p s) (ht : ∑ s, p s = 1) (hb : ∀ i s, |b i s| = 1)
    (d : I → ℝ) {W : ℝ} (hV : variances ν d ≤ W) :
    Integrable (fun g => ∑ i, drift p d b i g) (iid ν I) ∧
      (∫ g, ∑ i, drift p d b i g ∂iid ν I) ≤ W := by
  classical
  let P := iid ν I
  let D := fun g => ∑ i, drift p d b i g
  have hdi (i : I) : Integrable (drift p d b i) P :=
    drift_integrable hi hp ht hb d i (g := id) measurable_id
      (measurePreserving_eval (fun _ : I => ν) i)
  have hd : Integrable D P := integrable_finsetSum _ fun i _ => hdi i
  have h₃ : (∫ g, D g ∂P) ≤ W := by
    unfold D
    rw [integral_finsetSum _ fun i _ => hdi i]
    exact (Finset.sum_le_sum fun i _ => drift_bound hi hm hv hp ht hb d i).trans hV
  exact ⟨hd, h₃⟩

set_option maxHeartbeats 1200000 in
theorem risk_finite (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0)
    (hv : Integrable (fun x => x^2) ν)
    (hp : ∀ s, 0 ≤ p s) (ht : ∑ s, p s = 1) (hb : ∀ i s, |b i s| = 1)
    (t : I → ℕ) (d : I → ℝ) {ε W : ℝ} (he : 0 < ε) (hW : 0 < W)
    (hV : variances ν d ≤ W) :
    (∫ g, chance p t d b ε g ∂iid ν I) ≤ W / ε^2 + √(W/2) := by
  classical
  let P := iid ν I
  let A := fun g => mean p (flag t d b ε g)
  have ⟨ha, h₂⟩ := riskBase hm hv hp ht hb t d he hV
  let D := fun g => ∑ i, drift p d b i g
  have ⟨hd, h₃⟩ := riskDrift hi hm hv hp ht hb d hV
  let a := √(W/2)
  have hpos : 0 < a := by unfold a; positivity
  have hq : Integrable (chance p t d b ε) P :=
    chance_int (p := fun _ => p) (fun _ => measurable_const) measurable_id
      (fun _ => hp) (fun _ => ht) t d b ε
  have hl (g : I → ℝ) : 4*a*(chance p t d b ε g - A g) ≤ 2*a^2 + D g := by
    have h := event_cost hp ht (potential d b g) (f := flag t d b ε g)
      (fun s => (flag_range t d b ε g s).1)
      (fun s => (flag_range t d b ε g s).2) hpos.le
    rw [add_sub_assoc] at h
    exact h.trans_eq (congrArg (2*a^2 + ·) (cost_eq p d b g))
  have ha' : Integrable A P := ha
  have hd' : Integrable D P := hd
  have h₄ : (∫ g, 4*a*(chance p t d b ε g - A g) ∂P) ≤ ∫ g, 2*a^2 + D g ∂P :=
    integral_mono ((hq.sub ha').const_mul (4*a)) ((integrable_const (2*a^2)).add hd') hl
  rw [integral_const_mul,integral_sub hq ha,integral_add (integrable_const _) hd,
    integral_const,probReal_univ,one_smul] at h₄
  change (∫ g, chance p t d b ε g ∂P) ≤ W / ε^2 + a
  apply le_of_mul_le_mul_left _ (show 0 < 4*a by positivity)
  have heq : a^2 = W/2 := sq_sqrt (by positivity)
  have h₂mul := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 4*a by positivity)
  nlinarith only [h₂mul, h₃, h₄, heq]

end
end FVTail
