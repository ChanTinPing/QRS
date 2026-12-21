module

public import Response.ERLower.HardWindow
@[expose] public section

open Real Finset Set Response.ER MeasureTheory
noncomputable section
namespace Response.ERLower

/-- Conditional-on-validity probability of missing two specified colours.
Only the real one-star prior is averaged here; no graph posterior product
property is assumed. -/
def pairAbsence (k : ℕ) (d : ℝ) (P : Law) :=
  ∑' j, poissonMass d j *
    ∫ u, avoiding k 2 (inputs u) / Z k (inputs u) ∂listLaw P j

theorem inverse_vertex {k j : ℕ} (hk : 2 ≤ k) (u : Fin j → UnitInterval) :
    (Z k (inputs u))⁻¹ ≤ 1 + ((k : ℝ)/((k : ℝ)-1))^j/k := by
  let a : ℝ := 1-1/(k : ℝ)
  let c : ℝ := k/((k : ℝ)-1)
  have hk0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkm : 0 < (k : ℝ)-1 := by
    have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have ha : 0 < a := base_pos hk
  have hv : 0 < vOne k (inputs u) :=
    mul_pos hk0 (avoiding_bounds hk _ (inputs_mem u)).1
  have hz := z_pos hk u
  have hmin : (k : ℝ)*a^j ≤ vOne k (inputs u) := by
    unfold vOne avoiding inputs
    simp only [List.map_ofFn,List.prod_ofFn,Function.comp_apply,Nat.cast_one,one_mul]
    apply mul_le_mul_of_nonneg_left _ hk0.le
    rw [show a^j = ∏ _ : Fin j, a by simp]
    apply Finset.prod_le_prod₀ (fun i _ => ha.le)
    intro i _
    unfold a
    have hu := (u i).property.1
    have h := div_le_div_of_nonneg_right (sub_le_self (1:ℝ) hu) hk0.le
    linarith
  have hc : a⁻¹ = c := by unfold a c; field_simp
  have hv' : (vOne k (inputs u))⁻¹ ≤ c^j/k := by
    refine (inv_le_inv₀ hv (mul_pos hk0 (pow_pos ha j))).mpr hmin |>.trans_eq ?_
    rw [mul_inv,← inv_pow,hc,div_eq_mul_inv,mul_comm]
  have h := z_fraction hk _ (inputs_mem u)
  have hp : 0 < vOne k (inputs u) / (1+vOne k (inputs u)) := div_pos hv (by positivity)
  calc
    _ ≤ (vOne k (inputs u) / (1+vOne k (inputs u)))⁻¹ := (inv_le_inv₀ hz hp).mpr h
    _ = 1 + (vOne k (inputs u))⁻¹ := by field_simp; ring
    _ ≤ _ := add_le_add_right hv' 1

theorem pair_absence_bound {k : ℕ} (hk : 2 ≤ k) {d : ℝ} (hd : 0 ≤ d) (P : Law) :
    pairAbsence k d P ≤
      exp (-2*d*(1-wild P)/k) + exp (-d*(1-2*wild P)/((k:ℝ)-1))/k := by
  let c : ℝ := k/((k:ℝ)-1)
  let a : ℝ := 1-2*(1-wild P)/k
  have hk0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkm : 0 < (k:ℝ)-1 := by
    have h : (2:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hA (j : ℕ) : poissonMass d j *
      (∫ u, avoiding k 2 (inputs u) / Z k (inputs u) ∂listLaw P j) ≤
      poissonMass d j * ((1+c^j/k)*a^j) := by
    apply mul_le_mul_of_nonneg_left _ (mass_nonneg hd j)
    rw [← expected_two,← integral_const_mul]
    have : IsProbabilityMeasure (listLaw P j) := by unfold listLaw; infer_instance
    have hv := V_cont k j 2
    have hm : ∀ u : Fin j → UnitInterval, Z k (inputs u) ≠ 0 := fun u => (z_pos hk u).ne'
    apply integral_mono ((hv.div (continuous_Z hk j) hm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
      ((continuous_const.mul hv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    intro u
    have hw := (avoiding_bounds hk _ (inputs_mem u)).2.1
    change avoiding k 2 (inputs u) / Z k (inputs u) ≤ (1+c^j/k) * avoiding k 2 (inputs u)
    rw [div_eq_mul_inv,mul_comm (1+c^j/k)]
    exact mul_le_mul_of_nonneg_left (inverse_vertex hk u) hw
  have hsum : HasSum (fun j => poissonMass d j * ((1+c^j/k)*a^j))
      (exp (-2*d*(1-wild P)/k) + exp (-d*(1-2*wild P)/((k:ℝ)-1))/k) := by
    have h₁ := poisson_pgf d a
    have h₂ := (poisson_pgf d (c*a)).div_const (k:ℝ)
    rw [show d*(a-1) = -2*d*(1-wild P)/k by unfold a; ring] at h₁
    rw [show d*(c*a-1) = -d*(1-2*wild P)/((k:ℝ)-1) by unfold c a; field_simp; ring] at h₂
    apply (h₁.add h₂).congr_fun
    intro j
    rw [mul_pow]
    ring
  apply hasSum_le hA _ hsum
  apply Summable.hasSum
  apply Summable.of_nonneg_of_le _ hA hsum.summable
  intro j
  apply mul_nonneg (mass_nonneg hd j)
  apply integral_nonneg
  intro u
  exact div_nonneg (avoiding_bounds hk _ (inputs_mem u)).2.1 (z_pos hk u).le

end Response.ERLower

#print axioms Response.ERLower.inverse_vertex
#print axioms Response.ERLower.pair_absence_bound
