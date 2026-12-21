module

public import ChainBoundary
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import ChainExterior
@[expose] public section

/-!
# Deterministic middle sites in an exhaustion

The finite-volume law below has the actual exterior variances. The
transfer to a single underlying disorder space needs only one-volume
marginal identities. It never couples different volumes independently.
-/

namespace BoundaryGap

open MeasureTheory ProbabilityTheory Real FiniteField SpinChain ChainBoundary
noncomputable section

variable {L : ℕ} {β σ : ℝ}

def sd (σ : ℝ) (i : Fin L) := √(ChainExterior.var σ i)

def marginal (L : ℕ) (σ : ℝ) : Measure (Draw L) :=
  (std (Edge L)).prod (Measure.pi
    (fun i : Fin L => gaussianReal 0 (ChainExterior.var σ i).toNNReal))

def scale (σ : ℝ) (d : Draw L) : Draw L := (d.1, fun i => sd σ i * d.2 i)

/-- Convert the standard exterior Gaussian coordinates to the actual
fields with the prescribed variances. -/
theorem scaled (L : ℕ) (σ : ℝ) :
    MeasurePreserving (scale σ) (disorder L) (marginal L σ) := by
  let f (i : Fin L) (x : ℝ) := sd σ i * x
  have hs : MeasurePreserving (fun h : Fin L → ℝ => fun i => f i (h i)) (std (Fin L))
      (Measure.pi (fun i : Fin L => gaussianReal 0 (ChainExterior.var σ i).toNNReal)) := by
    refine ⟨by unfold f; fun_prop, ?_⟩
    have he (i : Fin L) : NNReal.mk (sd σ i ^ 2) (sq_nonneg _) =
        (ChainExterior.var σ i).toNNReal := by
      apply NNReal.eq
      exact Real.sq_sqrt'
    unfold std GaussianMeasure.product
    rw [Measure.pi_map_pi (f := f) (fun _ => (measurable_const.mul measurable_id).aemeasurable)]
    simp only [f, gaussianReal_map_const_mul, mul_zero, he, mul_one, Pi.zero_apply]
  exact (MeasurePreserving.id _).prod hs

/-- In these coordinates the field vector d.2 already carries the
couplings to the exterior. -/
def difference (β σ : ℝ) (i : Fin L) (d : Draw L) :=
  mag β σ (fun _ => 1) i d - mag β σ (fun _ => -1) i d

theorem measurable_difference (β σ : ℝ) (i : Fin L) : Measurable (difference β σ i) := by
  unfold difference mag Covariance.mean law Covariance.law Covariance.norm Covariance.ray
    charge energy
  fun_prop

theorem abs_difference (β σ : ℝ) (i : Fin L) (d : Draw L) :
    |difference β σ i d| ≤ 2 :=
  (abs_sub _ _).trans (by
    linarith [magnetization_bound β σ (fun _ => 1) i d,
      magnetization_bound β σ (fun _ => -1) i d])

private theorem scale_law (β σ : ℝ) (c : Fin L → ℝ) (d : Draw L) :
    law β σ c (scale σ d) = law β σ (fun i => c i * sd σ i) d := by
  have he (x : Spin L) : charge c (scale σ d).2 x =
      charge (fun i => c i * sd σ i) d.2 x := by
    unfold charge
    exact Finset.sum_congr rfl fun i _ => by rw [scale]; dsimp only; ring
  simp only [law, he]
  rfl

theorem scale_difference (β σ : ℝ) (i : Fin L) (d : Draw L) :
    difference β σ i (scale σ d) = mag β σ (sd σ) i d - mag β σ (-(sd σ)) i d := by
  simp only [difference, mag, scale_law, one_mul, neg_one_mul]
  rfl

theorem gap_formula (β σ : ℝ) (i : Fin L) :
    (∫ d, difference β σ i d ^ 2 ∂marginal L σ) = gap β σ (sd σ) i := by
  have hs := scaled L σ
  rw [← hs.map_eq, integral_map hs.measurable.aemeasurable
    ((measurable_difference β σ i).pow_const 2).aestronglyMeasurable]
  simp only [scale_difference, gap]

/-- The marginal on the left need only be the image of the underlying
disorder for this one volume. -/
theorem transfer {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → Draw L}
    (hm : AEMeasurable f μ) (h : μ.map f = marginal L σ) (β : ℝ) (i : Fin L) :
    (∫ ω, difference β σ i (f ω) ^ 2 ∂μ) = gap β σ (sd σ) i := by
  rw [← integral_map hm ((measurable_difference β σ i).pow_const 2).aestronglyMeasurable,
    h, gap_formula]

def size (n : ℕ) : ℕ := 4^(n+1)

abbrev Selection := ∀ n, Fin (size n)

def left (j : Selection) (n : ℕ) : ℤ := -((j n).val : ℤ)

def block (j : Selection) (n : ℕ) : Set ℤ :=
  Set.Ico (left j n) (left j n + size n)

def Middle (j : Selection) : Prop :=
  ∀ n, size n ≤ 4*(j n).val ∧ 4*(j n).val < 3*size n

theorem at_origin (j : Selection) (n : ℕ) : left j n + (j n).val = 0 :=
  neg_add_cancel _

theorem nested {j : Selection} (h : Middle j) : Monotone (block j) := by
  apply monotone_nat_of_le_succ
  intro n
  have hg : 4*size n ≤ size (n+1) := by unfold size; rw [pow_succ _ (n+1), mul_comm]
  have hp := BlockLoss.translated_nesting hg (h n).1 (h n).2 (h (n+1)).1 (h (n+1)).2
  have hi := (j n).isLt
  have hi' := (j (n+1)).isLt
  intro x hx
  simp only [block, Set.mem_Ico, left] at hx ⊢
  omega

theorem exhaust {j : Selection} (h : Middle j) :
    ∀ x : ℤ, ∃ N, ∀ n ≥ N, x ∈ block j n := by
  have hg (n : ℕ) : n + 1 ≤ 4^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; omega
  intro x
  refine ⟨x.natAbs, ?_⟩
  intro n hn
  have hs := h n
  have hh : 4*(n+1) ≤ size n := by
    unfold size
    rw [pow_succ]
    have := hg n
    omega
  simp only [block, Set.mem_Ico, left]
  omega

/-- Choose every site deterministically, using only temperature, decay
and the volume. No randomness appears in the selected sites. -/
theorem selection (H : Positive) (hσ : 1/2 < σ) (hu : σ < 1) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∃ j : Selection, Middle j ∧
      ∀ n, 1/2 ≤ square β σ (sd σ) (j n) ∧ 2 ≤ gap β σ (sd σ) (j n) := by
  obtain ⟨β₀, hav⟩ := average H (by linarith : 0 ≤ σ) hu
  refine ⟨β₀, ?_⟩
  intro β hb
  have pick (n : ℕ) : ∃ i : Fin (size n), size n ≤ 4*i.val ∧ 4*i.val < 3*size n ∧
      1/2 ≤ square β σ (sd σ) i ∧ 2 ≤ gap β σ (sd σ) i := by
    have hh : size n = 4 * 4^n := by unfold size; rw [pow_succ, mul_comm]
    apply middle (by positivity : 0 < 4^n) hh
    refine hav β hb _ (by unfold size; positivity) _ ?_
    intro i
    rw [sd, sq_sqrt (ChainExterior.var_nonneg _ _)]
    exact ChainExterior.var_floor hσ i
  choose j h₁ h₂ h₃ h₄ using pick
  exact ⟨j, fun n => ⟨h₁ n, h₂ n⟩, fun n => ⟨h₃ n, h₄ n⟩⟩

open Filter
open scoped Topology

/-- The finite-volume second-moment test excludes even convergence in
probability to zero. No restriction is placed on the coupling of volumes. -/
theorem no_convergence {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hm : ∀ n, Measurable (f n))
    (hb : ∀ n x, |f n x| ≤ 2) (he : ∀ n, 2 ≤ ∫ x, (f n x)^2 ∂μ) :
    ¬ TendstoInMeasure μ f atTop (fun _ => 0) := by
  intro h
  obtain ⟨s, _, hs⟩ := h.exists_seq_tendsto_ae
  have ht : Tendsto (fun n => ∫ x, f (s n) x ^ 2 ∂μ) atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (F := fun n x => f (s n) x ^ 2)
      (f := fun _ => 0) (fun _ => 4) (fun n => ((hm _).pow_const 2).aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro n
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs, abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hb _ x) 2).trans_eq (by norm_num)
    · filter_upwards [hs] with x hx
      simpa using hx.pow 2
  have hle := ge_of_tendsto ht (Eventually.of_forall fun n => he (s n))
  norm_num at hle

end

end BoundaryGap
