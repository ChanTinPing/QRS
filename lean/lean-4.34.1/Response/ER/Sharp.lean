module

public import Response.ER.Monotone
@[expose] public section
open Real MeasureTheory Finset ProbabilityTheory
noncomputable section
namespace Response.ER
variable {k : ℕ} {j : ℕ}

def hard : Law := ⟨Measure.dirac origin, by infer_instance⟩

theorem hard_energy (hk : 2 ≤ k) :
    energy k hard hard = -log (1-1/(k:ℝ)) := by
  rw [energy_loss hk]
  simp [loss,hard,q,origin]

theorem V_cont (k j a : ℕ) :
    Continuous (fun u : Fin j → UnitInterval => avoiding k a (inputs u)) := by
  simp only [avoiding,inputs,List.map_ofFn,List.prod_ofFn,Function.comp_apply]
  refine continuous_finsetProd
    (f := fun x (u : Fin j → UnitInterval) =>
      1 - ((a : ℕ) : ℝ) * (1 - (u x : ℝ)) / k)
    (Finset.univ : Finset (Fin j)) ?_
  intro i _
  fun_prop

theorem expected_log (hk : 2 ≤ k) (P : Law) (j : ℕ) :
    (∫ u, log (vOne k (inputs u)) ∂listLaw P j) = log k - j * energy k P hard := by
  have : IsProbabilityMeasure (listLaw P j) := by unfold listLaw; infer_instance
  have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let g (x : UnitInterval) := log (q k x origin)
  have hg : Continuous g :=
    (show Continuous (fun x : UnitInterval => q k x origin) by unfold q; fun_prop).log
      (fun u => (q_pos hk u origin).ne')
  have h (u : Fin j → UnitInterval) : log (vOne k (inputs u)) = log k + ∑ i, g (u i) := by
    have e : vOne k (inputs u) = k * ∏ i, q k (u i) origin := by
      simp [vOne,avoiding,inputs,List.map_ofFn,List.prod_ofFn,q,origin]
    rw [e,log_mul hp.ne' (prod_pos (fun i _ => q_pos hk (u i) origin)).ne',
      log_prod (fun i _ => (q_pos hk (u i) origin).ne')]
  have e (i : Fin j) : (∫ u, g (u i) ∂listLaw P j) = -energy k P hard := by
    have he : MeasurePreserving (fun u : Fin j → UnitInterval => u i) (listLaw P j) P.toMeasure :=
      measurePreserving_eval (α := fun _ => UnitInterval) (fun _ => P.toMeasure) i
    have hm := integral_map_of_stronglyMeasurable (μ := listLaw P j) he.measurable hg.stronglyMeasurable
    rw [he.map_eq] at hm
    rw [← hm,energy_loss hk]
    simp [loss,hard,g,integral_neg]
  have hi (i : Fin j) : Integrable (fun u => g (u i)) (listLaw P j) :=
    (hg.comp (continuous_apply i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [h]
  rw [integral_add (integrable_const _) (integrable_finsetSum _ (fun i _ => hi i)),
    integral_finsetSum _ (fun i _ => hi i)]
  simp [e,sub_eq_add_neg]

theorem sharp_log (hk : 2 ≤ k) (u : Fin j → UnitInterval) :
    log (vOne k (inputs u)) - vOne k (inputs u)/2 -
        (k:ℝ)^2 * avoiding k 2 (inputs u)/2 ≤ log (Z k (inputs u)) ∧
    log (Z k (inputs u)) ≤ log (vOne k (inputs u)) := by
  have hh := inputs_mem u
  have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨ha,hb,hc⟩ := avoiding_bounds hk _ hh
  let v := vOne k (inputs u)
  let z := Z k (inputs u)
  let w := (k:ℝ)^2 * avoiding k 2 (inputs u)
  have hv : 0 < v := mul_pos hp ha
  have hz : 0 < z := z_pos hk u
  have hw : 0 ≤ w := by unfold w; positivity
  have ht : w ≤ v^2 := by
    unfold w v vOne
    rw [mul_pow]
    gcongr
  have hl : v-z ≤ w/2 := by
    have h := (bonferroni hk _ hh).1
    unfold v z vOne w
    nlinarith only [h,mul_nonneg hp.le hb]
  have hr : v ≤ z*(1+v) := (div_le_iff₀ (by positivity)).mp (z_fraction hk _ hh)
  constructor
  · have h := log_le_sub_one_of_pos (div_pos hv hz)
    rw [log_div hv.ne' hz.ne'] at h
    have hh' : v/z ≤ 1+v/2+w/2 := by
      rw [div_le_iff₀ hz]
      apply le_of_mul_le_mul_left _ hv
      nlinarith only [mul_le_mul_of_nonneg_right hl hv.le,
        mul_le_mul_of_nonneg_right hr hw, mul_le_mul_of_nonneg_right ht hz.le]
    change log v - v/2 - w/2 ≤ log z
    linarith
  · apply log_le_log hz
    unfold vOne
    rw [← eval_singles hk]
    apply eval_mono _ hh
    intro s
    unfold live singles
    split
    · positivity
    · rename_i h
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
end Response.ER
