module

public import FVExteriorSigned
@[expose] public section

/-!
# Selecting a deterministic site before translating the disorder

The sign estimate bounds the average of squared magnetizations. The
selected site at each scale depends on the law, not the sample. Its
shift to the origin preserves the product law and all truncations.
-/

namespace FVExterior
open MeasureTheory Filter SpinChain ChainBoundary FiniteField Real BoundaryGap
open InfiniteExterior (Ω naturalCut)
open WeakUniqueness (contrast)
open scoped Topology
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {L : ℕ} {σ β τ C : ℝ}

private def site_sq (ν : Measure ℝ) (β σ : ℝ) (i : Fin L) :=
  ∫ ω, mag β σ 1 i (project L 0 σ ω) ^ 2 ∂μ ν

private theorem difference_eq (β σ : ℝ) (i : Fin L) (d : Draw L) :
    difference β σ i d = 2 * mag β σ 1 i d := by
  change mag β σ 1 i d - mag β σ (-1) i d = _
  rw [flip_mag]
  ring

private theorem square_int (β σ : ℝ) (i : Fin L) :
    Integrable (fun ω => mag β σ 1 i (project L 0 σ ω) ^ 2) (μ ν) := by
  have hm : Measurable (fun d : Draw L => mag β σ 1 i d) := by
    convert (measurable_difference β σ i).div_const 2 using 1
    funext d
    rw [difference_eq]
    ring
  refine .of_bound (((hm.comp (measurable_project _ _ _)).pow_const 2).aestronglyMeasurable)
    1 (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _)
    (magnetization_bound β σ 1 i (project L 0 σ ω)) 2

private theorem site_le (ν : Measure ℝ) [IsProbabilityMeasure ν] (β σ : ℝ) (i : Fin L) :
    site_sq ν β σ i ≤ 1 := by
  refine le_trans (integral_mono (square_int β σ i) (integrable_const (1 : ℝ)) ?_) (by simp)
  intro ω
  simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _)
    (magnetization_bound β σ 1 i (project L 0 σ ω)) 2

private theorem mag_identity (ν : Measure ℝ) [IsProbabilityMeasure ν] (β σ : ℝ) (L : ℕ) :
    (∫ ω, test β σ 1 overlap (project L 0 σ ω) ∂μ ν) =
      (∑ i : Fin L, site_sq ν β σ i) / (L : ℝ) := by
  have hsite (d : Draw L) (i : Fin L) :
      (∑ z : Spin L × Spin L,
        Covariance.base (law β σ 1 d) (law β σ 1 d) z * site z i) = mag β σ 1 i d ^ 2 := by
    rw [Fintype.sum_prod_type, sq]
    exact Covariance.rep_mul _ (fun x => vec x i) (fun x => vec x i)
  have h (d : Draw L) :
      test β σ 1 overlap d = (∑ i, mag β σ 1 i d ^ 2) / (L : ℝ) := by
    unfold test pair Covariance.mean
    simp only [overlap_fin, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [hsite]
  simp only [h]
  rw [integral_div, integral_finsetSum _ (fun i _ => square_int β σ i)]
  rfl

private def shift (z : ℤ) (ω : Ω) (e : Key) := ω (z+e.1, z+e.2)

private theorem preserving (ν : Measure ℝ) [IsProbabilityMeasure ν] (z : ℤ) :
    MeasurePreserving (shift z) (μ ν) (μ ν) := by
  have hi : Function.Injective (fun e : Key => (z+e.1,z+e.2)) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simpa using h
  exact ⟨by unfold shift; fun_prop, Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : Key => ν) hi⟩

private theorem shifted (L : ℕ) (z : ℤ) (σ : ℝ) (ω : Ω) :
    project L 0 σ (shift z ω) = project L z σ ω := by
  have h (i : Fin L) (n : ℕ) :
      naturalCut 0 σ i n (shift z ω) = naturalCut z σ i n ω := by
    simp only [naturalCut, shift, zero_add, ← add_assoc, ← add_sub_assoc, add_zero]
  simp only [project, field, h, shift, zero_add]

private theorem gap_shifted (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β σ : ℝ) (z : ℤ) (i : Fin L) :
    (∫ ω, difference β σ i (project L z σ ω) ^ 2 ∂μ ν) = 4 * site_sq ν β σ i := by
  have he (ω : Ω) : difference β σ i (project L z σ ω) ^ 2 =
      difference β σ i (project L 0 σ (shift z ω)) ^ 2 := by rw [shifted]
  have hm := (((measurable_difference β σ i).comp
    (measurable_project L 0 σ)).pow_const 2).aestronglyMeasurable
    (μ := (μ ν).map (shift z))
  simp only [Function.comp_apply] at hm
  simp only [he]
  rw [← integral_map (preserving ν z).measurable.aemeasurable hm, (preserving ν z).map_eq]
  simp only [difference_eq, mul_pow, integral_const_mul, site_sq]
  norm_num

private theorem middle_site {k : ℕ} (hk : 0 < k) (hlen : L = 4*k)
    (hav : (3 : ℝ)/4 ≤ (∑ i : Fin L, site_sq ν β σ i) / (L : ℝ)) :
    ∃ i : Fin L, L ≤ 4*i.val ∧ 4*i.val < 3*L ∧ 1/2 ≤ site_sq ν β σ i := by
  let a : Fin L := ⟨k, by omega⟩
  let b : Fin L := ⟨3*k, by omega⟩
  have hm : (Finset.Ico a b).Nonempty :=
    ⟨a, Finset.mem_Ico.mpr ⟨le_rfl, show k < 3*k by omega⟩⟩
  have hcard : (Fintype.card (Fin L) : ℝ) ≤ 2 * ((Finset.Ico a b).card : ℝ) := by
    rw [Fintype.card_fin, Fin.card_Ico]
    exact_mod_cast (show L ≤ 2*(3*k-k) by omega)
  have hl : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hav' := (le_div_iff₀ hl).mp hav
  obtain ⟨i, hi, hsq⟩ := BlockLoss.middle_site (site_sq ν β σ) _ hm
    (site_le ν β σ) hcard (by rw [Fintype.card_fin]; linarith)
  have ht := Finset.mem_Ico.mp hi
  change k ≤ i.val ∧ i.val < 3*k at ht
  exact ⟨i, by omega, by omega, hsq⟩

/-- Only the large scales need carry the second-moment bound. Fix an
arbitrary middle site at each of the finitely many other scales. -/
theorem selection (hσ : 1/2 < σ) (hu : σ < 1)
    (hm : (∫ x, x ∂ν) = 0) (hv : 0 < ∫ x, x^2 ∂ν)
    (hb : 0 < β) (ht : 0 < τ) (hcross : FVCompare.Crossing ν τ C)
    (hl : Large ν σ β) :
    ∃ j : Selection, Middle j ∧
      ∀ᶠ n in atTop, 2 ≤ ∫ ω, contrast project β σ j n ω ^ 2 ∂μ ν := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (signed_large 0 hσ hu hm hv hb ht hcross hl)
  have pick (n : ℕ) : ∃ i : Fin (size n), size n ≤ 4*i.val ∧ 4*i.val < 3*size n ∧
      (N ≤ size n → 1/2 ≤ site_sq ν β σ i) := by
    have hh : size n = 4 * 4^n := by unfold size; rw [pow_succ, mul_comm]
    have hk : 0 < 4^n := by positivity
    by_cases he : N ≤ size n
    · have hav := hN _ he
      rw [mag_identity] at hav
      obtain ⟨i,h₁,h₂,h₃⟩ := middle_site hk hh hav
      exact ⟨i,h₁,h₂,fun _ => h₃⟩
    · exact ⟨⟨4^n,by omega⟩, by simp only; omega, by simp only; omega,
        fun h => (he h).elim⟩
  choose j h₁ h₂ h₃ using pick
  refine ⟨j, fun n => ⟨h₁ n,h₂ n⟩, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  have hg (m : ℕ) : m+1 ≤ 4^m := by
    induction m with
    | zero => simp
    | succ n ih => rw [pow_succ]; omega
  have hs : N ≤ size n := by have := hg n; unfold size; rw [pow_succ]; omega
  change 2 ≤ ∫ ω, difference β σ (j n) (project (size n) (left j n) σ ω) ^ 2 ∂μ ν
  rw [gap_shifted]
  linarith [h₃ n hs]

end
end FVExterior
