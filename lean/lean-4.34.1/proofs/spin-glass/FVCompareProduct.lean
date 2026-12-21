module

public import FVCompareScalar
public import Mathlib.MeasureTheory.Integral.Pi
@[expose] public section

/-! # Replacement along an arbitrary finite edge set -/

namespace FVCompare
open MeasureTheory ProbabilityTheory
noncomputable section

variable {I : Type} [Fintype I]

section Resample

variable [DecidableEq I] {Z : Type} [MeasurableSpace Z]

private theorem resample (μ : I → Measure Z) [∀ j, IsProbabilityMeasure (μ j)] (i : I) :
    MeasurePreserving (fun p : (I → Z) × Z => Function.update p.1 i p.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
  refine ⟨measurable_update', (Measure.pi_eq fun s hs => ?_).symm⟩
  have he : (fun p : (I → Z) × Z => Function.update p.1 i p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi (Function.update s i Set.univ)) ×ˢ (s i) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h i⟩
      by_cases hj : j = i
      · simp [hj]
      · simpa [hj] using h j
    · rintro ⟨h, h'⟩ j
      by_cases hj : j = i
      · simpa [hj] using h'
      · simpa [hj] using h j
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs), he, Measure.prod_prod,
    Measure.pi_pi]
  have ht := Finset.mem_univ i
  rw [← Finset.prod_erase_mul _ (fun j => μ j (Function.update s i Set.univ j)) ht]
  simp only [Function.update_self, measure_univ, mul_one]
  refine Eq.trans ?_ (Finset.prod_erase_mul _ (fun j => μ j (s j)) ht)
  congr 1
  exact Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]

/-- Integrate along the chosen coordinate first, keeping the others fixed. -/
private theorem integral_resample (μ : I → Measure Z) [∀ j, IsProbabilityMeasure (μ j)] (i : I)
    {f : (I → Z) → ℝ} (hf : Integrable f (Measure.pi μ)) :
    (∫ x, f x ∂Measure.pi μ) =
      ∫ x, ∫ t, f (Function.update x i t) ∂μ i ∂Measure.pi μ := by
  have hm := resample μ i
  have he := integral_map hm.measurable.aemeasurable
    (f := f) (by rw [hm.map_eq]; exact hf.aestronglyMeasurable)
  rw [hm.map_eq] at he
  exact he.trans (integral_prod _ (hm.integrable_comp_of_integrable hf))

end Resample

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {r : ℝ → ℝ} {τ K : ℝ}

private def hybrid [DecidableEq I] (r : ℝ → ℝ) (τ : ℝ) (S : Finset I)
    (z : I → ℝ × ℝ) (i : I) : ℝ :=
  if i ∈ S then repl r τ (z i) else (z i).1

omit [Fintype I] in
private theorem hybrid_meas [DecidableEq I] (hm : Measurable r) (τ : ℝ) (S : Finset I) :
    Measurable (hybrid r τ S) := by
  apply Measurable.of_eval
  intro i
  by_cases h : i ∈ S
  · simpa only [hybrid, h, ite_true, Function.comp_def] using (meas_repl hm τ).comp
      (measurable_pi_apply i (X := fun _ : I => ℝ × ℝ))
  · simpa only [hybrid, h, ite_false] using
      (measurable_pi_apply i (X := fun _ : I => ℝ × ℝ)).fst

omit [Fintype I] in
private theorem hybrid_old [DecidableEq I] {S : Finset I} {i : I} (hi : i ∉ S)
    (z : I → ℝ × ℝ) (d : ℝ × ℝ) :
    hybrid r τ S (Function.update z i d) = Function.update (hybrid r τ S z) i d.1 := by
  funext j
  by_cases h : j = i
  · simp [h, hybrid, hi]
  · simp [h, hybrid]

omit [Fintype I] in
private theorem hybrid_new [DecidableEq I] (S : Finset I) (i : I)
    (z : I → ℝ × ℝ) (d : ℝ × ℝ) :
    hybrid r τ (insert i S) (Function.update z i d) =
      Function.update (hybrid r τ S z) i (repl r τ d) := by
  funext j
  by_cases h : j = i
  · simp [h, hybrid]
  · simp [h, hybrid]

set_option maxHeartbeats 400000 in
private theorem telescope [DecidableEq I] (hr : Shrink ν r τ K)
    (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0) (hv : 0 < ∫ x, x^2 ∂ν)
    {H : (I → ℝ) → ℝ} (hH : Measurable H) (hB : ∀ x, |H x| ≤ 1)
    {c : I → ℝ} {b : ℝ} (hc : ∀ i, 0 ≤ c i ∧ c i ≤ b)
    (hs : ∀ x i, ∃ F, Smooth F ∧ ∀ t, H (Function.update x i t) = F (c i*t))
    (S : Finset I) :
    (∫ z, H (fun i => (z i).1) ∂Measure.pi (fun _ : I => joint ν)) ≤
      (∫ z, H (hybrid r τ S z) ∂Measure.pi (fun _ : I => joint ν)) +
        S.card * (price ν r τ * b^3) := by
  let μ := fun _ : I => joint ν
  let G (T : Finset I) (z : I → ℝ × ℝ) := H (hybrid r τ T z)
  have hG (T : Finset I) : Integrable (G T) (Measure.pi μ) :=
    bounded_integrable (hH.comp (hybrid_meas hr.meas _ _)) (fun _ => hB _)
  induction S using Finset.induction_on with
  | empty => unfold hybrid; simp
  | @insert i S his ih =>
    let R (T : Finset I) (z : I → ℝ × ℝ) :=
      ∫ d, G T (Function.update z i d) ∂joint ν
    have hR (T : Finset I) : Integrable (R T) (Measure.pi μ) :=
      ((resample μ i).integrable_comp_of_integrable (hG T)).integral_prod_left
    have hstep (z : I → ℝ × ℝ) :
        R S z ≤ R (insert i S) z + price ν r τ * b^3 := by
      unfold R G
      simp_rw [hybrid_old his, hybrid_new]
      exact compare_one hr hi hm hv
        (H := fun t => H (Function.update (hybrid r τ S z) i t))
        (hH.comp (by fun_prop)) (fun _ => hB _) (hc i).1 (hc i).2 (hs _ i)
    have hstep' : (∫ z, R S z ∂Measure.pi μ) ≤
        (∫ z, R (insert i S) z + price ν r τ * b^3 ∂Measure.pi μ) :=
      integral_mono (hR S)
        ((hR (insert i S)).add (integrable_const (price ν r τ * b^3))) hstep
    have hu : (∫ z, G S z ∂Measure.pi μ) ≤
        (∫ z, G (insert i S) z ∂Measure.pi μ) + price ν r τ * b^3 := by
      rw [integral_resample μ i (hG S), integral_resample μ i (hG (insert i S))]
      change (∫ z, R S z ∂Measure.pi μ) ≤ (∫ z, R (insert i S) z ∂Measure.pi μ) + _
      rwa [integral_add (hR _) (integrable_const _), integral_const, probReal_univ,
        one_smul] at hstep'
    rw [Finset.card_insert_of_notMem his, Nat.cast_add, Nat.cast_one]
    let C := price ν r τ * b^3
    let newIntegral := ∫ z, G (insert i S) z ∂Measure.pi μ
    have hsum : (newIntegral + C) + (S.card : ℝ) * C =
        newIntegral + ((S.card : ℝ) + 1) * C := by ring
    exact ih.trans ((add_le_add_left hu _).trans_eq hsum)

theorem replace_all [DecidableEq I] (hr : Shrink ν r τ K)
    (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0) (hv : 0 < ∫ x, x^2 ∂ν)
    {H : (I → ℝ) → ℝ} (hH : Measurable H) (hB : ∀ x, |H x| ≤ 1)
    {c : I → ℝ} {b : ℝ} (hc : ∀ i, 0 ≤ c i ∧ c i ≤ b)
    (hs : ∀ x i, ∃ F, Smooth F ∧ ∀ t, H (Function.update x i t) = F (c i*t))
    {D : ℝ} (hD : ∀ x : I → ℝ,
      (∫ g, H (fun i => r (x i) + τ * g i) ∂Measure.pi (fun _ : I => gaussianReal 0 1)) ≤ D) :
    (∫ x, H x ∂Measure.pi (fun _ : I => ν)) ≤ D + price ν r τ * Fintype.card I * b^3 := by
  let μ := Measure.pi (fun _ : I => ν)
  let γ := Measure.pi (fun _ : I => gaussianReal 0 1)
  let L (z : (I → ℝ) × (I → ℝ)) := H (fun i => r (z.1 i) + τ * z.2 i)
  have hrm := hr.meas
  have hL : Measurable L := by unfold L; fun_prop
  have ihL : Integrable L (μ.prod γ) := bounded_integrable hL (fun _ => hB _)
  have hle : (∫ z, L z ∂μ.prod γ) ≤ D := by
    rw [integral_prod _ ihL]
    exact (integral_mono ihL.integral_prod_left (integrable_const D) hD).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  have he := measurePreserving_arrowProdEquivProdArrow ℝ ℝ I (fun _ => ν)
    (fun _ => gaussianReal 0 1)
  have h₀ : (∫ z, H (fun i => (z i).1) ∂Measure.pi (fun _ : I => joint ν)) =
      ∫ x, H x ∂μ := by
    exact (he.integral_comp' (fun z => H z.1)).trans
      (by rw [integral_fun_fst H, probReal_univ, one_smul])
  have h₁ : (∫ z, H (hybrid r τ Finset.univ z) ∂Measure.pi (fun _ : I => joint ν)) ≤ D := by
    unfold hybrid
    simp only [Finset.mem_univ, ite_true]
    exact (he.integral_comp' L).le.trans hle
  have h := telescope hr hi hm hv hH hB hc hs Finset.univ
  rw [h₀, Finset.card_univ] at h
  exact h.trans (add_le_add h₁ (le_of_eq (by ring)))

end
end FVCompare
