module

public import FVExteriorSplit
public import FVExteriorSpec
public import FVCompareSpec
@[expose] public section

/-!
# Exact internal and remote decompositions on the line

The remote rectangle couples the L sites of the interval to L sites
on its right after skipping R exterior sites. Both decompositions
leave all unused disorder fixed.
-/

namespace FVExterior
open MeasureTheory Filter SpinChain ChainBoundary FiniteField Real
open InfiniteExterior (Ω naturalCut)
open scoped Topology
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {L : ℕ} {σ β : ℝ}

private def inside (L : ℕ) (z : ℤ) (e : Edge L) : Key :=
  (z + e.1.val, z + e.2.val)

private theorem inside_inj (L : ℕ) (z : ℤ) : Function.Injective (inside L z) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  simp [inside] at h ⊢
  omega

private theorem inside_field (z : ℤ) (σ : ℝ) (i : Fin L) (ω : Ω) :
    field z σ i (erase (inside L z) ω) = field z σ i ω := by
  have h₁ (k : ℕ) : (z - 1 - k, z + i.val) ∉ Set.range (inside L z) := by
    rintro ⟨⟨a,b⟩, h⟩
    simp only [inside, Prod.mk.injEq] at h
    omega
  have h₂ (k : ℕ) : (z + i.val, z + L + k) ∉ Set.range (inside L z) := by
    rintro ⟨⟨a,b⟩, h⟩
    simp only [inside, Prod.mk.injEq] at h
    omega
  simp only [field, naturalCut, erase, h₁, h₂, ↓reduceIte]

private theorem sum_exp (f : Spin L → ℝ) : ∑ x, exp (f x) ≠ 0 :=
  (Finset.sum_pos (fun i _ => exp_pos (f i)) Finset.univ_nonempty).ne'

theorem inside_estimate (z : ℤ) (hl : Large ν σ β) :
    ∀ᶠ n : ℕ in atTop, 7/8 ≤ ∫ ω,
      test β σ 1 (fun w => overlap w ^ 2) (project n z σ ω) ∂μ ν := by
  obtain ⟨N,h⟩ := hl
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with n hn hn'
  let D := fun x : Ω × (Edge n → ℝ) => (x.2, fun i : Fin n => field z σ i x.1)
  have hD : Measurable D := measurable_snd.prodMk
    (Measurable.of_eval fun i => (measurable_field z σ i).comp measurable_fst)
  have he (ω : Ω) : project n z σ ω =
      D (erase (inside n z) ω, chosen (inside n z) ω) := by
    simp only [D, inside_field]
    rfl
  let := erase_prob ν (inside n z)
  obtain ⟨heq, hi⟩ := split_test (inside_inj n z) hD β σ z (ae_of_all (μ ν) he)
    (fun w => overlap w ^ 2)
  rw [heq]
  refine le_trans ?_ (integral_mono (integrable_const (7/8 : ℝ)) hi ?_)
  · simp
  intro ω
  exact (show (7:ℝ)/8 ≤ 1 - 1/8 by norm_num).trans
    (sub_le_comm.mp (h n hn hn' (fun x => exp (β * charge 1 (fun i => field z σ i ω) x))
      (fun _ => (exp_pos _).le) (sum_exp _)))

private def remote (L R : ℕ) (z : ℤ) (e : Edge L) : Key :=
  (z + e.1.val, z + L + ((R + e.2.val : ℕ) : ℤ))

private theorem remote_inj (L R : ℕ) (z : ℤ) : Function.Injective (remote L R z) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  simp [remote] at h ⊢
  omega

def weight (σ : ℝ) (R : ℕ) (e : Edge L) : ℝ :=
  ((L - e.1.val + (R + e.2.val) : ℕ) : ℝ)^(-σ)

def increment (σ : ℝ) (R : ℕ) (g : Edge L → ℝ) (i : Fin L) :=
  ∑ j : Fin L, weight σ R (i,j) * g (i,j)

private theorem cut_remote (z : ℤ) (σ : ℝ) (i : Fin L) (R n : ℕ) (hn : R+L ≤ n) (ω : Ω) :
    naturalCut z σ i n ω - naturalCut z σ i n (erase (remote L R z) ω) =
      increment σ R (chosen (remote L R z) ω) i := by
  let k := remote L R z
  let f := fun j : Fin L => weight σ R (i,j) * chosen k ω (i,j)
  have h₁ (r : ℕ) : (z - 1 - r, z + i.val) ∉ Set.range (remote L R z) := by
    rintro ⟨⟨a,b⟩, h⟩
    simp only [remote, Prod.mk.injEq] at h
    omega
  have hf : increment σ R (chosen k ω) i =
      ∑ r ∈ Finset.range n, ∑ j : Fin L, if R + j.val = r then f j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (show R + j.val < n by omega))]
  unfold naturalCut
  rw [← Finset.sum_sub_distrib, hf]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : ∃ j : Fin L, R + j.val = r
  · obtain ⟨j,rfl⟩ := h
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j), ite_eq_left rfl]
    · have h₂ : (z + i.val, z + L + ((R+j.val : ℕ) : ℤ)) ∈ Set.range (remote L R z) :=
        ⟨(i,j),rfl⟩
      simp only [erase, h₁, h₂, ↓reduceIte, mul_zero, add_zero, add_sub_cancel_left]
      rfl
    · intro j' _ hj'
      exact ite_eq_right (show R + j'.val ≠ R + j.val by omega)
  · have h₂ : (z + i.val, z + L + r) ∉ Set.range (remote L R z) := by
      rintro ⟨⟨a,b⟩, hb⟩
      apply h
      simp only [remote, Prod.mk.injEq] at hb
      exact ⟨b, by omega⟩
    push Not at h
    simp only [erase, h₁, h₂, h, ↓reduceIte, sub_self, Finset.sum_const_zero]

def add_window (L R : ℕ) (z : ℤ) (σ : ℝ) (x : Ω × (Edge L → ℝ)) : Draw L :=
  ((project L z σ x.1).1, fun i => field z σ i x.1 + increment σ R x.2 i)

theorem measurable_add_window (L R : ℕ) (z : ℤ) (σ : ℝ) :
    Measurable (add_window L R z σ) := by
  refine ((measurable_project L z σ).comp measurable_fst).fst.prodMk
    (Measurable.of_eval fun i => ((measurable_field z σ i).comp measurable_fst).add ?_)
  unfold increment
  fun_prop

private theorem reconstruct (L R : ℕ) (z : ℤ) (hσ : 1/2 < σ)
    (hm : (∫ x, x ∂ν) = 0) (hv : 0 < ∫ x, x^2 ∂ν) :
    ∀ᵐ ω ∂μ ν, project L z σ ω =
      add_window L R z σ (erase (remote L R z) ω, chosen (remote L R z) ω) := by
  filter_upwards [all_exteriors_ae hσ hm hv] with ω hω
  apply Prod.ext
  · funext e
    have h : (z + e.1.val, z + e.2.val) ∉ Set.range (remote L R z) := by
      rintro ⟨⟨a,b⟩, he⟩
      simp only [remote, Prod.mk.injEq] at he
      omega
    exact (ite_eq_right h).symm
  · funext i
    let k := remote L R z
    let a := increment σ R (chosen k ω) i
    have he : Tendsto (fun n => naturalCut z σ i n (erase k ω)) atTop
        (𝓝 (field z σ i ω - a)) := by
      apply ((hω L z i).sub (tendsto_const_nhds (x := a))).congr'
      filter_upwards [eventually_ge_atTop (R+L)] with n hn
      exact sub_eq_iff_eq_add'.mpr (sub_eq_iff_eq_add.mp (cut_remote z σ i R n hn ω))
    change field z σ i ω = field z σ i (erase k ω) + a
    exact (sub_add_cancel _ _).symm.trans (congrArg (· + a) he.limsup_eq.symm)

private def prior (β σ : ℝ) (d : Draw L) (x : Spin L) :=
  exp (β * charge 1 d.2 x + β * energy false σ d.1 x)

private def coupling (β σ : ℝ) (R : ℕ) (g : Edge L → ℝ) (x : Spin L) :=
  ∑ e : Edge L, β * weight σ R e * g e * (vec x e.1 * (1 : ℝ))

private theorem window_law (z : ℤ) (β σ : ℝ) (R : ℕ) (ω : Ω) (g : Edge L → ℝ) :
    law β σ 1 (add_window L R z σ (ω,g)) =
      Covariance.law (prior β σ (project L z σ ω)) (coupling β σ R g) 1 := by
  let h := fun i : Fin L => field z σ i ω
  have hq (x : Spin L) :
      β * charge 1 (fun i => h i + increment σ R g i) x =
        β * charge 1 h x + coupling β σ R g x := by
    rw [charge, charge, coupling, Fintype.sum_prod_type, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.one_apply, one_mul, add_mul, mul_add, increment, Finset.sum_mul,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have he : Covariance.ray (fun x => exp (β * charge 1 (fun i => h i + increment σ R g i) x))
      (energy false σ (project L z σ ω).1) β =
      Covariance.ray (prior β σ (project L z σ ω)) (coupling β σ R g) 1 := by
    funext x
    rw [Covariance.ray, Covariance.ray, prior, hq, one_mul, ← exp_add, ← exp_add,
      add_right_comm]
    rfl
  unfold law add_window Covariance.law Covariance.norm
  dsimp only
  rw [he]

theorem window_estimate {τ C a b : ℝ} (z : ℤ) (hσ : 1/2 < σ)
    (hm : (∫ x, x ∂ν) = 0) (hv : 0 < ∫ x, x^2 ∂ν)
    (hcross : FVCompare.Crossing ν τ C) (hL : 0 < L) (R : ℕ) (ha : 0 < a)
    (h : ∀ e : Edge L, a ≤ β * weight σ R e ∧ β * weight σ R e ≤ b) :
    (∫ ω, test β σ 1 qneg (project L z σ ω) ∂μ ν) ≤
      Scales.D (τ * a * (L : ℝ)) + C * ((L : ℝ) * L) * b^3 := by
  have := erase_prob ν (remote L R z)
  obtain ⟨he, hi⟩ := split_test (remote_inj L R z) (measurable_add_window L R z σ) β σ z
    (reconstruct L R z hσ hm hv) qneg
  rw [he]
  refine le_trans (integral_mono hi (integrable_const
    (Scales.D (τ * a * (L : ℝ)) + C * ((L : ℝ) * L) * b^3)) ?_) (by simp)
  intro ω
  have : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  have ht := hcross (prior β σ (project L z σ ω)) vec
    (fun (_ : Spin L) (_ : Fin L) => (1 : ℝ)) (fun _ => (exp_pos _).le)
    (sum_exp _) (fun x i => abs_sign x i) (by simp) (fun e => β * weight σ R e) a b ha h
  have ho (z : Spin L × Spin L) :
      ((L : ℝ)⁻¹ * ∑ i : Fin L, vec z.1 i * vec z.2 i) = overlap z := by
    rw [overlap_fin, div_eq_inv_mul]
    rfl
  have hn : (L : ℝ) ≠ 0 := by positivity
  simp only [Fintype.card_fin, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel₀ hn, ho, Real.sqrt_mul_self (Nat.cast_nonneg L)] at ht
  simp only [test, window_law]
  unfold coupling
  simp only [mul_one]
  exact ht

end
end FVExterior
