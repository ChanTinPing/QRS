module

public import FVTailPrice
@[expose] public section

/-!
# A finite maximal inequality with simultaneous arrivals

Stop just after the first time the absolute partial sum exceeds ε.
Two variables may arrive at the same time, for instance at equal
distances to the left and right of one spin. Each off-diagonal term
has mean zero after integrating out one of its latest coordinates
while keeping all other coordinates fixed.
-/

namespace FVTail
open MeasureTheory
open FVTerminal (iid withEdge_le)
noncomputable section

variable {I : Type} [Fintype I] {ν : Measure ℝ} [IsProbabilityMeasure ν]

def partialSum (t : I → ℕ) (d : I → ℝ) (k : ℕ) (g : I → ℝ) :=
  ∑ i, if t i < k then d i * g i else 0

def hit (t : I → ℕ) (d : I → ℝ) (ε : ℝ) : Set (I → ℝ) :=
  {g | ∃ k, ε < |partialSum t d k g|}

def alive (t : I → ℕ) (d : I → ℝ) (ε : ℝ) (j : I) : Set (I → ℝ) :=
  {g | ∀ k ≤ t j, |partialSum t d k g| ≤ ε}

def stop (t : I → ℕ) (d : I → ℝ) (ε : ℝ) (j : I) :=
  (alive t d ε j).indicator (fun g => d j * g j)

variable (t : I → ℕ) (d : I → ℝ) (ε : ℝ)

theorem measurable_partialSum (k : ℕ) : Measurable (partialSum t d k) := by
  apply Finset.measurable_fun_sum
  intro i _
  by_cases h : t i < k
  · simp only [ite_eq_left h]; fun_prop
  · simp only [ite_eq_right h]; fun_prop

theorem measurable_abs_partialSum (k : ℕ) :
    Measurable (fun g => |partialSum t d k g|) := by
  simp only [← Real.norm_eq_abs]
  exact (measurable_partialSum t d k).norm

theorem measurable_hit : MeasurableSet (hit t d ε) := by
  rw [hit, Set.ofPred_exists]
  exact MeasurableSet.iUnion fun k =>
    measurableSet_lt measurable_const (measurable_abs_partialSum t d k)

theorem measurable_alive (j : I) : MeasurableSet (alive t d ε j) := by
  rw [alive,Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro k
  by_cases h : k ≤ t j
  · simp only [h,true_implies]
    exact measurableSet_le (measurable_abs_partialSum t d k) measurable_const
  · simp [h]

theorem stop_squares (hε : 0 < ε) (g : I → ℝ) :
    (hit t d ε).indicator (fun _ => ε^2) g ≤ (∑ i, stop t d ε i g)^2 := by
  classical
  by_cases h : g ∈ hit t d ε
  · rw [Set.indicator_of_mem h]
    change ∃ k, ε < |partialSum t d k g| at h
    let k := Nat.find h
    have hk : ε < |partialSum t d k g| := Nat.find_spec h
    have he (i : I) : g ∈ alive t d ε i ↔ t i < k := by
      refine ⟨fun ha => lt_of_not_ge fun hh => hk.not_ge (ha k hh),?_⟩
      intro hi l hl
      exact le_of_not_gt (Nat.find_min h (hl.trans_lt hi))
    have hs : ∑ i, stop t d ε i g = partialSum t d k g := by
      exact Finset.sum_congr rfl fun i _ => by simp only [stop,Set.indicator,he]
    rw [hs,← sq_abs (partialSum t d k g)]
    exact pow_le_pow_left₀ hε.le hk.le _
  · rw [Set.indicator_of_notMem h]
    exact sq_nonneg _

theorem alive_update [DecidableEq I] {i j : I} (hle : t i ≤ t j)
    (g : I → ℝ) (u : ℝ) : Function.update g j u ∈ alive t d ε i ↔ g ∈ alive t d ε i := by
  have he (k : ℕ) (hk : k ≤ t i) :
      partialSum t d k (Function.update g j u) = partialSum t d k g := by
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a = j
    · subst a
      simp only [ite_eq_right (not_lt.mpr (hk.trans hle))]
    · rw [Function.update_of_ne ha]
  exact forall_congr' fun k => forall_congr' fun hk => by rw [he k hk]

theorem pair_integrable (hv : Integrable (fun x => x^2) ν) (i j : I) :
    Integrable (fun g => stop t d ε i g * stop t d ε j g) (iid ν I) := by
  have h (k : I) : MemLp (stop t d ε k) 2 (iid ν I) := by
    have h₂ : MemLp id 2 ν :=
      (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr hv
    have hg : MemLp (fun g => g k) 2 (iid ν I) :=
      h₂.comp_measurePreserving (measurePreserving_eval (fun _ : I => ν) k)
    exact (hg.const_mul (d k)).indicator (measurable_alive t d ε k).nullMeasurableSet
  exact (h i).integrable_mul (h j)

theorem off_diag [DecidableEq I] (hm : (∫ x, x ∂ν) = 0)
    (hv : Integrable (fun x => x^2) ν) {i j : I} (hne : i ≠ j) (hle : t i ≤ t j) :
    (∫ g, stop t d ε i g * stop t d ε j g ∂iid ν I) ≤ 0 := by
  apply withEdge_le j (pair_integrable t d ε hv i j)
  intro g
  by_cases h : g ∈ alive t d ε j
  · have he (u : ℝ) : stop t d ε i (Function.update g j u) * stop t d ε j (Function.update g j u) =
        stop t d ε i g * d j * u := by
      have hi : g ∈ alive t d ε i := fun k hk => h k (hk.trans hle)
      have hi' := (alive_update t d ε hle g u).mpr hi
      have hj' := (alive_update t d ε (le_refl (t j)) g u).mpr h
      simp only [stop, Set.indicator_of_mem hi, Set.indicator_of_mem hi',
        Set.indicator_of_mem hj', Function.update_of_ne hne, Function.update_self, mul_assoc]
    simp only [he]
    rw [integral_const_mul, hm, mul_zero]
  · simp only [stop, Set.indicator, alive_update t d ε (le_refl (t j)), h, ↓reduceIte,
      mul_zero,integral_zero,le_refl]

theorem diagonal (hv : Integrable (fun x => x^2) ν) (i : I) :
    (∫ g, stop t d ε i g * stop t d ε i g ∂iid ν I) ≤ d i^2 * ∫ x, x^2 ∂ν := by
  have he := measurePreserving_eval (fun _ : I => ν) i
  have hi : Integrable (fun g => d i^2 * (g i)^2) (iid ν I) :=
    (he.integrable_comp_of_integrable hv).const_mul _
  apply (integral_mono (pair_integrable t d ε hv i i) hi ?_).trans_eq
  · have hh := integral_map (μ := Measure.pi fun _ : I => ν) he.measurable.aemeasurable (f := fun x : ℝ => x^2)
      (by fun_prop)
    rw [he.map_eq] at hh
    rw [integral_const_mul, hh]
  · intro g
    by_cases h : g ∈ alive t d ε i
    · simp only [stop, Set.indicator_of_mem h, ← sq, mul_pow, le_refl]
    · simp only [stop, Set.indicator_of_notMem h, mul_zero]
      positivity

/-- The finite Kolmogorov maximal inequality for ordered groups of
independent increments of arbitrary finite second moment. -/
theorem maximal (hm : (∫ x, x ∂ν) = 0) (hv : Integrable (fun x => x^2) ν) (hε : 0 < ε) :
    (∫ g, (hit t d ε).indicator (fun _ => (1:ℝ)) g ∂iid ν I) ≤ variances ν d / ε^2 := by
  classical
  let P := iid ν I
  let f (i j : I) (g : I → ℝ) := stop t d ε i g * stop t d ε j g
  have hi (i j : I) : Integrable (f i j) P := pair_integrable t d ε hv i j
  have hi' (i) : Integrable (fun g => ∑ j, f i j g) P :=
    integrable_finsetSum _ fun j _ => hi i j
  have he (g : I → ℝ) : (∑ i, stop t d ε i g)^2 = ∑ i, ∑ j, f i j g := by
    rw [sq, Finset.sum_mul]
    simp only [Finset.mul_sum, f]
  have hh (i) : (∫ g, ∑ j, f i j g ∂P) ≤ d i^2 * ∫ x, x^2 ∂ν := by
    rw [integral_finsetSum _ (fun j _ => hi i j)]
    have h : ∑ j, (if i = j then d i^2 * ∫ x, x^2 ∂ν else 0) =
        d i^2 * ∫ x, x^2 ∂ν := by simp
    refine (Finset.sum_le_sum ?_).trans_eq h
    intro j _
    by_cases heq : i = j
    · subst j
      rw [ite_eq_left rfl]
      exact diagonal t d ε hv i
    rw [ite_eq_right heq]
    rcases le_total (t i) (t j) with hle | hle
    · exact off_diag t d ε hm hv heq hle
    · have h' := off_diag t d ε hm hv (Ne.symm heq) hle
      simpa only [f, P, mul_comm] using h'
  have hf : Integrable (fun g => ∑ i, ∑ j, f i j g) P :=
    integrable_finsetSum _ fun i _ => hi' i
  have ha := integral_mono ((integrable_const (μ := P) (ε^2)).indicator
    (measurable_hit t d ε)) hf (fun g => (stop_squares t d ε hε g).trans_eq (he g))
  rw [integral_finsetSum _ (fun i _ => hi' i)] at ha
  have hc := ha.trans (Finset.sum_le_sum fun i _ => hh i)
  rw [le_div_iff₀ (by positivity : 0 < ε^2)]
  refine le_trans (le_of_eq ?_) hc
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  by_cases h : g ∈ hit t d ε <;> simp [h]

end
end FVTail
