module

public import Response.ER.Iteration
@[expose] public section
open MeasureTheory Real Set Filter
open scoped Topology
noncomputable section
namespace Response.ER
variable {k : ℕ} {d : ℝ}

theorem refined_message (hk : 2 ≤ k) {j : ℕ} (u : Fin j → UnitInterval) :
    (message hk u).val ≤ vOne k (inputs u)/2 + (k:ℝ)^2 * avoiding k 2 (inputs u)/2 := by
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
  have hl : Y k (inputs u) ≤ w/2 := by
    unfold w
    nlinarith only [(bonferroni hk _ hh).2,mul_nonneg hp.le hb]
  have hr : v ≤ z*(1+v) := (div_le_iff₀ (by positivity)).mp (z_fraction hk _ hh)
  change Y k (inputs u)/z ≤ v/2 + w/2
  rw [div_le_iff₀ hz]
  apply le_of_mul_le_mul_left _ hv
  nlinarith only [mul_le_mul_of_nonneg_right hl hv.le,
    mul_le_mul_of_nonneg_right hr hw,mul_le_mul_of_nonneg_right ht hz.le]

theorem refined_mean (hk : 2 ≤ k) (hd : 0 ≤ d) (P : Law) :
    let a := expectedMissing k d P
    wild (transform hk hd P) ≤ a/2 + a^2/2 := by
  have ht := mean_transform hk hd P (show Continuous (fun x : UnitInterval => x.val) from continuous_subtypeVal)
  have ha := (poisson_pgf d (missOne k P)).mul_left (k:ℝ)
  have hb := (poisson_pgf d (1-2*(1-wild P)/k)).mul_left ((k:ℝ)^2)
  rw [show d*(missOne k P-1) = -d*(1-wild P)/k by unfold missOne;ring] at ha
  rw [show d*(1-2*(1-wild P)/k-1) = -d*(1-wild P)/k + -d*(1-wild P)/k by ring,
    exp_add,← sq,← mul_pow] at hb
  apply hasSum_le _ ht ((ha.div_const 2).add (hb.div_const 2))
  intro j
  have : IsProbabilityMeasure (listLaw P j) := by unfold listLaw; infer_instance
  have hi := (continuous_subtypeVal.comp (continuous_message hk j)).integrable_of_hasCompactSupport
    (μ := listLaw P j) (HasCompactSupport.of_compactSpace _)
  have hv := ((V_cont k j 1).integrable_of_hasCompactSupport (μ := listLaw P j)
    (HasCompactSupport.of_compactSpace _)).const_mul (k:ℝ)
  have hw := ((V_cont k j 2).integrable_of_hasCompactSupport (μ := listLaw P j)
    (HasCompactSupport.of_compactSpace _)).const_mul ((k:ℝ)^2)
  have hu : (∫ u, (message hk u).val ∂listLaw P j) ≤
      (k:ℝ)*missOne k P^j/2 + (k:ℝ)^2 * (1-2*(1-wild P)/k)^j/2 := by
    rw [← expected_product,← expected_two,← integral_const_mul,← integral_const_mul,
      ← integral_div,← integral_div,← integral_add (hv.div_const _) (hw.div_const _)]
    exact integral_mono hi ((hv.div_const _).add (hw.div_const _)) (fun u => refined_message hk u)
  apply le_trans (mul_le_mul_of_nonneg_left hu (mass_nonneg hd j))
  exact le_of_eq (by ring)

theorem sharp_invariant (hk : 10000 ≤ k) (hl : 128 ≤ log k) (hd : d ∈ Icc (left k) (right k))
    (h : 0 ≤ d) (P : Law) (hp : P ∈ tests k) :
    wild (transform (by omega : 2 ≤ k) h P) ≤ 1/((k:ℝ)-1) := by
  have hx : (10000:ℝ) ≤ k := by exact_mod_cast hk
  have hx' : 0 < (k:ℝ) := by linarith
  have hm : 0 < (k:ℝ)-1 := by linarith
  have hs : 0 ≤ 1-wild P := by
    change wild P ≤ 2/((k:ℝ)-1) at hp
    exact sub_nonneg.mpr (hp.trans (by rw [div_le_iff₀ hm]; linarith))
  have ha : expectedMissing k d P ≤ expectedMissing k (left k) P := by
    unfold expectedMissing
    gcongr
    exact hd.1
  have hb : 0 ≤ expectedMissing k d P := by unfold expectedMissing; positivity
  apply (refined_mean (by omega) h P).trans
  apply le_trans _ (le_trans (small_error (s := wild P) (d := left k) hx hl rfl hp) ?_)
  · change _ ≤ expectedMissing k (left k) P/2 + expectedMissing k (left k) P^2/2
    gcongr
  · field_simp
    linarith

theorem variational_branch (hk : 10000 ≤ k) (hl : 128 ≤ log k)
    (hd : d ∈ Icc (left k) (right k)) :
    ∃ h : 0 < d, ∃ P : Law,
      (∀ Q : Law, (wild Q ≤ 1/((k:ℝ)-1) ∧ Q = transform (by omega : 2 ≤ k) h.le Q) ↔ Q = P) ∧
      Tendsto (fun n : ℕ => (transform (by omega : 2 ≤ k) h.le)^[n] hard) atTop (𝓝 P) ∧
      score k d = phi k d P ∧ IsLeast (Set.range (phi k d)) (min 0 (score k d)) := by
  obtain ⟨h,P,hp,hf,he,_⟩ := score_attained hk hd
  obtain ⟨_,R,hR,hm⟩ := global_minimum hk hl hd.1 hd.2
  have hx : (10000:ℝ) ≤ k := by exact_mod_cast hk
  have hx' : 0 < (k:ℝ)-1 := by linarith
  have hr := (hR P).mp ⟨hp,hf⟩
  subst R
  have hq : hard ∈ tests k := by
    change wild hard ≤ _
    rw [show wild hard = 0 by simp [wild,hard,origin]]
    positivity
  refine ⟨h,P,?_,iteration hk hd h P hp hf hard hq,he,he.symm ▸ hm⟩
  intro Q
  constructor
  · rintro ⟨ha,hb⟩
    exact (hR Q).mp ⟨ha.trans (div_le_div_of_nonneg_right (by norm_num) hx'.le),hb⟩
  rintro rfl
  exact ⟨(congrArg wild hf).le.trans (sharp_invariant hk hl hd h.le _ hp),hf⟩
end Response.ER
