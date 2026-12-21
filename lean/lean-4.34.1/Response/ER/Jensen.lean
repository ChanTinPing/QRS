module

public import Response.ER.Second
@[expose] public section
open MeasureTheory Real Finset
noncomputable section
namespace Response.ER
variable {k j : ℕ}

theorem tangent {x b : ℝ} (hx : 0 < x) (hb : 0 ≤ b) :
    log (1+x) ≤ log (1+b) + (x-b)/(1+b) := by
  have h := log_le_sub_one_of_pos (show 0 < (1+x)/(1+b) by positivity)
  rw [log_div (by positivity) (by positivity)] at h
  have ha : (1+x)/(1+b)-1=(x-b)/(1+b) := by field_simp;ring
  linarith

theorem pointwise (hk : 2 ≤ k) {b : ℝ} (hb : 0 ≤ b) (u : Fin j → UnitInterval) :
    log k - (∑ i, (1-(u i).val))/((k:ℝ)-1) - log (1+b) -
      (vOne k (inputs u) - b)/(1+b) ≤ log (Z k (inputs u)) := by
  have h : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hv : 0 < vOne k (inputs u) :=
    mul_pos h (avoiding_bounds hk _ (inputs_mem u)).1
  have he := log_le_log (by positivity) (z_fraction hk _ (inputs_mem u))
  rw [log_div hv.ne' (by positivity)] at he
  linarith [log_product_lower hk u,tangent hv hb]

theorem expected_hard (P : Law) (j : ℕ) :
    (∫ u, ∑ i, (1-(u i).val) ∂listLaw P j) = j * (1-wild P) := by
  have : IsProbabilityMeasure (listLaw P j) := by unfold listLaw;infer_instance
  have h (i : Fin j) : Continuous (fun u : Fin j → UnitInterval => (u i).val) := by fun_prop
  have e (i : Fin j) : (∫ u, 1-(u i).val ∂listLaw P j) = 1-wild P := by
    have he : MeasurePreserving (fun u : Fin j → UnitInterval => u i) (listLaw P j) P.toMeasure :=
      measurePreserving_eval (α := fun _ => UnitInterval) (fun _ => P.toMeasure) i
    have hm := integral_map_of_stronglyMeasurable (μ := listLaw P j) he.measurable
      (show StronglyMeasurable (fun x : UnitInterval => x.val) from continuous_subtypeVal.stronglyMeasurable)
    rw [he.map_eq] at hm
    rw [integral_sub (integrable_const _) ((h i).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
    simp only [integral_const,probReal_univ,one_smul,wild]
    exact congrArg (fun x => 1-x) hm.symm
  have hsub (i : Fin j) : Integrable (fun u => 1 - (u i).val) (listLaw P j) :=
    (continuous_const.sub (h i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ (fun i _ => hsub i)]
  simp [e]
  ring

theorem degree_lower (hk : 2 ≤ k) {b : ℝ} (hb : 0 ≤ b) (P : Law) (j : ℕ) :
    log k - j*(1-wild P)/((k:ℝ)-1) - log (1+b) -
      ((k:ℝ)*(missOne k P)^j-b)/(1+b) ≤
    ∫ u, log (Z k (inputs u)) ∂listLaw P j := by
  have : IsProbabilityMeasure (listLaw P j) := by unfold listLaw;infer_instance
  let g := fun u : Fin j → UnitInterval => ∑ i, (1-(u i).val)
  let v := fun u : Fin j → UnitInterval => vOne k (inputs u)
  have cg : Continuous g := by unfold g;fun_prop
  have cv : Continuous v := by
    simp only [v,vOne,avoiding,inputs,List.map_ofFn,List.prod_ofFn,Function.comp_apply]
    apply continuous_const.mul
    refine continuous_finsetProd
      (f := fun x (u : Fin j → UnitInterval) =>
        1 - ((1 : ℕ) : ℝ) * (1 - (u x : ℝ)) / k)
      (Finset.univ : Finset (Fin j)) ?_
    intro i _
    fun_prop
  have hg : Integrable g (listLaw P j) := cg.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hv : Integrable v (listLaw P j) := cv.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hv' : Integrable (fun u => (v u-b)/(1+b)) (listLaw P j) :=
    (hv.sub (integrable_const _)).div_const _
  have h₀ : Integrable (fun u => log k - g u / ((k:ℝ)-1)) (listLaw P j) :=
    (integrable_const _).sub (hg.div_const _)
  have h₁ : Integrable (fun u => log k - g u / ((k:ℝ)-1) - log (1+b)) (listLaw P j) :=
    h₀.sub (integrable_const _)
  have h₂ : Integrable (fun u => log k - g u / ((k:ℝ)-1) - log (1+b) - (v u-b)/(1+b))
      (listLaw P j) := h₁.sub hv'
  have hh := integral_mono h₂ (((continuous_Z hk j).log (fun u => (z_pos hk u).ne')).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (fun u => pointwise hk hb u)
  rw [integral_sub h₁ hv',integral_sub h₀ (integrable_const _),integral_sub (integrable_const _)
    (hg.div_const _),integral_div,integral_div,integral_sub hv (integrable_const _)] at hh
  simp only [g,v,vOne,integral_const_mul,expected_hard,expected_product,
    integral_const,probReal_univ,one_smul] at hh
  exact hh
end Response.ER
