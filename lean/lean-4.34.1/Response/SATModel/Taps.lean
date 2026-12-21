module

public import Response.SATModel.Convolution
@[expose] public section

/-!
# First two contrast levels of the real field

A shifted signed test carries a positive generating function in the
product of the two shift coordinates. Expose its constant and linear
terms exactly. For every remaining term just the *second* moment of
that product is enough. These are the two blocks G₀, G₁ in REAL-GRID.
-/

noncomputable section
namespace Response.SATModel.Field
open MeasureTheory Finset Real
open SAT (Input)
open scoped BigOperators

variable {ι : Type} [Fintype ι] {c : ι → ℝ} {x : ι → Input}

def tap (p q : Input) : ℝ :=
  2 * size p * size q * (1 - contrast p * contrast q)⁻¹

def level (c : ι → ℝ) (x : ι → Input) :=
  quad c (fun i j => tap (x i) (x j))

def lin (c : ι → ℝ) (x : ι → Input) (n : ℕ) :=
  2 * (∑ i, c i * size (x i) * contrast (x i)^n)^2

def high (c : ι → ℝ) (x : ι → Input) (r : ℝ) (n : ℕ) :=
  ∑ k ∈ range n, ((2*r)^(k+2) * (n+1).choose (k+2)) *
    (∑ i, c i * size (x i)^(k+2) * contrast (x i)^(n+1-(k+2)))^2

theorem powers_cut (c : ι → ℝ) (x : ι → Input) (r : ℝ) (n : ℕ) :
    powers c x r (n+1) =
    powers c x 0 (n+1) + r * (n+1) * lin c x n + high c x r n := by
  rw [powers_eq, powers_eq,sum_range_succ',sum_range_succ']
  conv_rhs => lhs; lhs; rw [sum_range_succ']
  simp [lin, high]
  ring

theorem lin_sum (c : ι → ℝ) (hx : ∀ i, Pos (x i)) :
    HasSum (lin c x) (level c x) := by
  have ht (i j : ι) : |contrast (x i) * contrast (x j)| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hx j).contrast.le).trans_lt (hx i).contrast
  have hs := hasSum_sum (s := univ) fun i _ => hasSum_sum (s := univ)
    fun j _ => ((hasSum_geometric_of_abs_lt_one (ht i j)).mul_left
      (2 * size (x i) * size (x j))).mul_left (c i * c j)
  apply hs.congr_fun
  intro n
  rw [lin,sq,sum_mul_sum]
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [mul_pow]
  ring

theorem high_bound (c : ι → ℝ) (x : ι → Input) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    (n : ℕ) : high c x r n ≤ r^2 * high c x 1 n := by
  unfold high
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  rw [mul_pow,mul_one]
  have h : r^(k+2) ≤ r^2 := pow_le_pow_of_le_one hr.1 hr.2 (by omega)
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)) (sq_nonneg _))
    (le_of_eq (by ring))

variable {r : ℝ}

theorem level_nonneg (hx : ∀ i, Pos (x i)) : 0 ≤ level c x := by
  rw [← (lin_sum c hx).tsum_eq]
  exact tsum_nonneg fun n => by unfold lin; positivity

theorem tail_sum (hc : ∑ i, c i = 0) (hx : ∀ i, Pos (x i)) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun n : ℕ => high c x r n / (n+1))
      (energy c x r - energy c x 0 - r * level c x) := by
  apply (((energy_sum hc hx hr).sub
    (energy_sum hc hx ⟨le_rfl,zero_le_one⟩)).sub ((lin_sum c hx).mul_left r)).congr_fun
  intro n
  rw [powers_cut c x r n]
  field_simp
  ring

theorem remainder_nonneg (hc : ∑ i, c i = 0) (hx : ∀ i, Pos (x i)) :
    0 ≤ energy c x 1 - energy c x 0 - level c x := by
  have h := tail_sum hc hx (r := 1) ⟨zero_le_one,le_rfl⟩
  rw [one_mul] at h
  rw [← h.tsum_eq]
  apply tsum_nonneg
  intro n
  apply div_nonneg _ (by positivity)
  unfold high
  exact sum_nonneg fun i _ => by positivity

theorem energy_cut (hc : ∑ i, c i = 0) (hx : ∀ i, Pos (x i)) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    energy c x r ≤ energy c x 0 + r * level c x +
      r^2 * (energy c x 1 - energy c x 0 - level c x) := by
  have h := tail_sum hc hx (r := 1) ⟨zero_le_one,le_rfl⟩
  rw [one_mul] at h
  have hb := hasSum_le (fun n => show high c x r n / (n+1) ≤ r^2 * (high c x 1 n / (n+1)) by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (high_bound c x hr n) (by positivity))
      (tail_sum hc hx hr) (h.mul_left (r^2))
  linarith only [hb]

def volume (u : Input) := u.1.val * u.2.val

theorem volume_mem (u : Input) : volume u ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg u.1.property.1 u.2.property.1,
    (mul_le_of_le_one_right u.1.property.1 u.2.property.2).trans u.1.property.2⟩

variable {u v : Input}

theorem cross_cut (hc : ∑ i, c i = 0) (hx : ∀ i, Pos (x i)) (hu : Pos u) :
    cross c x u u ≤ energy c x 0 + volume u * level c x +
      (volume u)^2 * (energy c x 1 - energy c x 0 - level c x) := by
  have h : cross c x u u = energy c x (volume u) := by
    simp only [cross,energy,quad,cost_step hu (hx _) (hx _),mul_sub,sum_sub_distrib,
      ← sum_mul,← mul_sum,hc,mul_zero,zero_mul,sub_zero,volume]
  rw [h]
  exact energy_cut hc hx (volume_mem u)

theorem cross_jensen (hc : ∑ i, c i = 0) (hx : ∀ i, Pos (x i))
    (hu : Pos u) (hv : Pos v) : 2*cross c x u v ≤ cross c x u u + cross c x v v := by
  have h := cross_combined hc hx ![1,-1] ![u,v] (by
    intro i
    fin_cases i
    · exact hu
    · exact hv)
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,cross_symm c x v u] at h
  linarith only [h]

variable {μ : Measure Input} [IsProbabilityMeasure μ]

/-- A two-tap quadratic majorant. The coefficients are raw first and
second moments of the product, not the squares of the arm means. -/
theorem averaged_cut (hc : ∑ i, c i = 0) (hx : ∀ i, Pos (x i))
    (hp : ∀ᵐ u ∂μ, Pos u) {a b : ℝ}
    (ha : (∫ u, volume u ∂μ) ≤ a) (hb : (∫ u, (volume u)^2 ∂μ) ≤ b) :
    (∫ u, ∫ v, cross c x u v ∂μ ∂μ) ≤
      b * energy c x 1 + (1-b) * energy c x 0 + (a-b) * level c x := by
  let L := energy c x 1 - energy c x 0 - level c x
  let f := fun u => energy c x 0 + volume u * level c x + (volume u)^2 * L
  have iv (n : ℕ) : Integrable (fun u => (volume u)^n) μ := by
    apply (integrable_const (1 : ℝ)).mono' (by unfold volume; fun_prop)
    filter_upwards with u
    rw [norm_pow,Real.norm_eq_abs,abs_of_nonneg (volume_mem u).1]
    exact pow_le_one₀ (volume_mem u).1 (volume_mem u).2
  have iv1 : Integrable volume μ := by simpa using iv 1
  have it : Integrable (fun u => energy c x 0 + volume u * level c x) μ :=
    (integrable_const (energy c x 0) (μ := μ)).add (iv1.mul_const (level c x))
  have hi : Integrable f μ := it.add ((iv 2).mul_const L)
  have hc' : Integrable (fun p : Input × Input => cross c x p.1 p.2) (μ.prod μ) := by
    apply (integrable_const (energy c x 1)).mono' (cross_measurable c x).aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp,
      Measure.quasiMeasurePreserving_snd.ae hp] with p hu hv
    rw [Real.norm_eq_abs]
    exact cross_bound hc hx hu hv
  have hb' : (∫ p : Input × Input, 2*cross c x p.1 p.2 ∂μ.prod μ) ≤
      ∫ p : Input × Input, f p.1 + f p.2 ∂μ.prod μ := by
    apply integral_mono_ae (hc'.const_mul 2) ((hi.comp_fst μ).add (hi.comp_snd μ))
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp,
      Measure.quasiMeasurePreserving_snd.ae hp] with p hu hv
    exact (cross_jensen hc hx hu hv).trans (add_le_add (cross_cut hc hx hu) (cross_cut hc hx hv))
  have ha' : (∫ u, f u ∂μ) ≤ energy c x 0 + a * level c x + b * L := by
    dsimp [f]
    rw [integral_add it ((iv 2).mul_const L),integral_add (integrable_const _)
      (iv1.mul_const (level c x)),integral_const,probReal_univ,one_smul,integral_mul_const,
      integral_mul_const]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right ha (level_nonneg hx)))
      (mul_le_mul_of_nonneg_right hb (remainder_nonneg hc hx))
  rw [integral_const_mul,integral_prod _ hc',integral_add (hi.comp_fst μ) (hi.comp_snd μ),
    integral_fun_fst,integral_fun_snd,probReal_univ,one_smul] at hb'
  dsimp [L] at ha'
  linarith only [ha',hb']

#print axioms averaged_cut
end Response.SATModel.Field
