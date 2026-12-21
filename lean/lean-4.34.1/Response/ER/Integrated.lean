module

public import Response.ER.Sharp
@[expose] public section
open Real MeasureTheory
noncomputable section
namespace Response.ER
variable {k : ℕ} {d : ℝ}

theorem expected_two (k j : ℕ) (P : Law) :
    (∫ u, avoiding k 2 (inputs u) ∂listLaw P j) = (1 - 2*(1-wild P)/k)^j := by
  have hf : Integrable (fun u : UnitInterval => (u:ℝ)) P.toMeasure :=
    continuous_subtypeVal.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e : (∫ u, 1 - 2*(1-(u:ℝ))/k ∂P.toMeasure) = 1 - 2*(1-wild P)/k := by
    have hi : Integrable (fun u : UnitInterval => 2*(1-u.val)/(k:ℝ)) P.toMeasure :=
      (((integrable_const (1:ℝ)).sub hf).const_mul _).div_const _
    rw [integral_sub (integrable_const (1:ℝ)) hi, integral_div,integral_const_mul,
      integral_sub (integrable_const (1:ℝ)) hf]
    simp [wild]
  simp only [avoiding,inputs,List.map_ofFn,List.prod_ofFn,Function.comp_apply,
    Nat.cast_ofNat,listLaw]
  rw [integral_fin_nat_prod_eq_prod (fun _ (u : UnitInterval) => 1 - 2*(1-u.val)/(k:ℝ))]
  simp [e]

theorem sandwich (hk : 2 ≤ k) (P : Law) (j : ℕ) :
    let t := log k - j * energy k P hard
    let a := (k:ℝ)*missOne k P^j
    let b := (k:ℝ)^2 * (1 - 2*(1-wild P)/k)^j
    let z := ∫ u, log (Z k (inputs u)) ∂listLaw P j
    t - a/2 - b/2 ≤ z ∧ z ≤ t := by
  dsimp only
  have : IsProbabilityMeasure (listLaw P j) := by unfold listLaw; infer_instance
  have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hi : Integrable (fun u => log (Z k (inputs u))) (listLaw P j) :=
    ((continuous_Z hk j).log (fun u => (z_pos hk u).ne')).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hv : Continuous (fun u : Fin j → UnitInterval => vOne k (inputs u)) :=
    continuous_const.mul (V_cont k j 1)
  have ht := (hv.log fun u => (mul_pos hp (avoiding_bounds hk _ (inputs_mem u)).1).ne'
      ).integrable_of_hasCompactSupport (μ := listLaw P j) (HasCompactSupport.of_compactSpace _)
  have ha := hv.integrable_of_hasCompactSupport (μ := listLaw P j)
    (HasCompactSupport.of_compactSpace _)
  have hb := ((V_cont k j 2).integrable_of_hasCompactSupport (μ := listLaw P j)
    (HasCompactSupport.of_compactSpace _)).const_mul ((k:ℝ)^2)
  have hd : Integrable (fun u => log (vOne k (inputs u)) - (k:ℝ)*avoiding k 1 (inputs u)/2)
      (listLaw P j) := ht.sub (ha.div_const _)
  unfold vOne at ha
  rw [← expected_log hk,← expected_product,← expected_two,← integral_const_mul,
    ← integral_const_mul,← integral_div,← integral_div,
    ← integral_sub ht (ha.div_const _),← integral_sub hd (hb.div_const _)]
  exact ⟨integral_mono ((ht.sub (ha.div_const _)).sub (hb.div_const _)) hi
    (fun u => (sharp_log hk u).1),integral_mono hi ht (fun u => (sharp_log hk u).2)⟩

theorem vertex_sandwich (hk : 2 ≤ k) (hd : 0 ≤ d) (P : Law) :
    let t := log k - d * energy k P hard
    let a := expectedMissing k d P
    t - a/2 - a^2/2 ≤ vertex k d P ∧ vertex k d P ≤ t := by
  have ht := ((mass_total hd).mul_right (log k)).sub ((mass_mean hd).mul_right (energy k P hard))
  rw [one_mul] at ht
  have ha := (poisson_pgf d (missOne k P)).mul_left (k:ℝ)
  have hb := (poisson_pgf d (1-2*(1-wild P)/k)).mul_left ((k:ℝ)^2)
  rw [show d*(missOne k P-1) = -d*(1-wild P)/k by unfold missOne;ring] at ha
  rw [show d*(1-2*(1-wild P)/k-1) = -d*(1-wild P)/k + -d*(1-wild P)/k by ring,
    exp_add,← sq,← mul_pow] at hb
  have hz : HasSum (fun j => poissonMass d j *
      ∫ u, log (Z k (inputs u)) ∂listLaw P j) (vertex k d P) := (summable_vertex hk hd P).hasSum
  constructor
  · apply hasSum_le _ ((ht.sub (ha.div_const 2)).sub (hb.div_const 2)) hz
    intro j
    apply le_trans _ (mul_le_mul_of_nonneg_left (sandwich hk P j).1 (mass_nonneg hd j))
    exact le_of_eq (by ring)
  · apply hasSum_le _ hz ht
    intro j
    apply le_trans (mul_le_mul_of_nonneg_left (sandwich hk P j).2 (mass_nonneg hd j))
    exact le_of_eq (by ring)

theorem sharp_lower (hk : 2 ≤ k) (hd : 0 ≤ d) (P : Law) :
    let a := expectedMissing k d P
    log k + d/2 * log (1-1/(k:ℝ)) - a/2 - a^2/2 ≤ phi k d P := by
  have he : phi k d P = vertex k d P + d / 2 * energy k P P := by
    unfold phi energy
    rw [integral_neg,mul_neg,← sub_eq_add_neg]
    rfl
  have h : 0 ≤ discrepancy k P hard := by
    by_cases hP : P = hard
    · rw [hP]; unfold discrepancy; linarith
    exact (strict_kernel hk hP).le
  unfold discrepancy at h
  rw [hard_energy hk] at h
  dsimp only
  rw [he]
  linarith only [(vertex_sandwich hk hd P).1,mul_nonneg hd h]
end Response.ER
