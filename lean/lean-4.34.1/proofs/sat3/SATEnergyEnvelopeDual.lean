module

public import SATEnergyFiniteHidden
@[expose] public section

/-! Exact cross entropy against a countable mixture. This avoids any
exchange of limits for an unbounded input alphabet. The pointwise
logarithm has the *same* sign in every summand at a given output. -/
noncomputable section
open scoped Classical Topology
open Finset MeasureTheory Response.SATGraph Filter Real
namespace Response.SATModel.ReverseReport.Cavity
variable {J Q : Type} [Countable J] [MeasurableSpace Q] {μ : Measure Q}

structure Envelope (μ : Measure Q) (p : J → ℝ) (u : J → Q → ℝ) (Z : Q → ℝ) : Prop where
  prob : ∀ j, 0 ≤ p j
  nn : ∀ j, ∀ᵐ q ∂μ, 0 ≤ u j q
  read : ∀ j, AEStronglyMeasurable (u j) μ
  mix : ∀ᵐ q ∂μ, HasSum (fun j => p j * u j q) (Z q)
  int : Integrable Z μ
  price : Integrable (fun q => cash (Z q)) μ

variable {p : J → ℝ} {u : J → Q → ℝ} {Z : Q → ℝ}

def cross (μ : Measure Q) (Z u : Q → ℝ) := ∫ q,u q * log (Z q) ∂μ

theorem Envelope.credit (h : Envelope μ p u Z) :
    HasSum (fun j => p j * cross μ Z (u j)) (∫ q,cash (Z q) ∂μ) := by
  let b (j : J) (q : Q) := p j * u j q * |log (Z q)|
  have ht : ∀ᵐ q ∂μ, HasSum (fun j => b j q) |cash (Z q)| := by
    filter_upwards [h.mix,ae_all_iff.mpr h.nn] with q hq ha
    rw [cash,abs_mul,abs_of_nonneg (show 0 ≤ Z q from
      (tsum_nonneg (fun j => mul_nonneg (h.prob j) (ha j))).trans_eq hq.tsum_eq)]
    exact hq.mul_right _
  have hh : HasSum (fun j => ∫ q,p j * u j q * log (Z q) ∂μ) (∫ q,cash (Z q) ∂μ) := by
    refine hasSum_integral_of_dominated_convergence b (fun j =>
      ((h.read j).const_mul _).mul
        (Real.measurable_log.comp_aemeasurable h.int.aemeasurable).aestronglyMeasurable)
      (fun j => ?_) (ht.mono fun _ hx => hx.summable)
      (h.price.abs.congr (ht.mono fun _ hx => hx.tsum_eq.symm)) ?_
    · filter_upwards [h.nn j] with q hq
      dsimp [b]
      rw [abs_mul,abs_of_nonneg (mul_nonneg (h.prob j) hq)]
    · exact h.mix.mono fun q hq => hq.mul_right _
  apply hh.congr_fun
  intro j
  unfold cross
  simp_rw [mul_assoc,integral_const_mul]

theorem Envelope.cross_int (h : Envelope μ p u Z) (j : J) (hj : p j ≠ 0) :
    Integrable (fun q => u j q * log (Z q)) μ := by
  have ha : Integrable (fun q => p j * (u j q * log (Z q))) μ := by
    refine h.price.norm.mono'
      (((h.read j).mul (Real.measurable_log.comp_aemeasurable h.int.aemeasurable).aestronglyMeasurable).const_mul _)
      ?_
    filter_upwards [h.mix,ae_all_iff.mpr h.nn] with q hq hn
    have hn' (i) := mul_nonneg (h.prob i) (hn i)
    have hz : 0 ≤ Z q := (tsum_nonneg hn').trans_eq hq.tsum_eq
    have hle := (hq.summable.le_tsum j (fun i _ => hn' i)).trans_eq hq.tsum_eq
    simp only [Real.norm_eq_abs, cash, ←mul_assoc,abs_mul,abs_of_nonneg hz,
      abs_of_nonneg (h.prob j),abs_of_nonneg (hn j)]
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  simpa only [←mul_assoc,inv_mul_cancel₀ hj,one_mul] using ha.const_mul (p j)⁻¹

theorem Envelope.rows_le (h : Envelope μ p u Z) {I : Type} [Fintype I] (j : I → J)
    (hj : Function.Injective j) :
    ∀ᵐ q ∂μ, ∑ i, p (j i)*u (j i) q ≤ Z q := by
  filter_upwards [h.mix,ae_all_iff.mpr h.nn] with q hq hn
  rw [← hq.tsum_eq]
  simpa only [sum_image hj.injOn, Function.comp_apply] using hq.summable.sum_le_tsum (univ.image j)
    (fun i _ => mul_nonneg (h.prob i) (hn i))

#print axioms Envelope.credit
#print axioms Envelope.cross_int
#print axioms Envelope.rows_le
end Response.SATModel.ReverseReport.Cavity
end

/-! For a fixed full bare edge, inject its four bit states into the
countable alphabet. Dropping all other bare edges from the logarithm
costs exactly the cross entropy with the truncated symbol prior. -/
noncomputable section
open scoped Classical Topology
open Finset MeasureTheory Response.SATGraph Filter Real
namespace Response.SATModel.ReverseReport.Cavity
variable {I J Q : Type} [Fintype I] [Countable J] [MeasurableSpace Q] {μ : Measure Q}
  {p : J → ℝ} {u : J → Q → ℝ} {Z : Q → ℝ} {a : I → ℝ}

theorem socket_code (a p u : I → ℝ) {Z : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hp : ∀ i,0 ≤ p i) (hu : ∀ i,0 ≤ u i)
    (hl : ∀ i,a i ≠ 0 → p i ≠ 0) (hz : ∑ i,p i*u i ≤ Z) :
    cash (∑ i,a i*u i) ≤ (∑ i,a i*u i)*log Z +
      ∑ i, a i*u i * (log (a i)-log (p i)) := by
  let x := fun i => a i * u i
  let y := fun i => p i * u i
  have hy (i) : 0 ≤ y i := mul_nonneg (hp i) (hu i)
  have hx (i) : 0 ≤ x i := mul_nonneg (ha i) (hu i)
  have hxy (i) : y i = 0 → x i = 0 := by
    contrapose!
    intro h
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h
    exact mul_ne_zero (hl i h₁) h₂
  have h := code_bound x y hx hy hxy
  rw [hrow,sub_le_iff_le_add] at h
  refine h.trans ?_
  rw [sum_mul,←sum_add_distrib,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : x i = 0
  · change x i * _ + cash (x i) ≤ x i * _ + x i * _
    simp [hi,cash]
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hi
  have hz' : 0 < ∑ j,y j :=
    (lt_of_le_of_ne (hy i) (Ne.symm (mt (hxy i) hi))).trans_le
      (single_le_sum (f:=y) (fun j _ => hy j) (mem_univ i))
  have hlog := mul_le_mul_of_nonneg_left (Real.log_le_log hz' hz) (hx i)
  change x i * (log (∑ j,y j) - log (p i*u i)) + x i * log (a i*u i) ≤
       x i * log Z + x i * (log (a i) - log (p i))
  rw [Real.log_mul (hl i h₁) h₂,Real.log_mul h₁ h₂]
  linarith only [hlog]

def emission (a : I → ℝ) (j : I → J) (u : J → Q → ℝ) (q : Q) :=
  ∑ i, a i * u (j i) q

theorem Envelope.integral_cross (h : Envelope μ p u Z) (j : I → J)
    (hl : ∀ i,a i ≠ 0 → p (j i) ≠ 0) :
    Integrable (fun q => emission a j u q * log (Z q)) μ ∧
      (∫ q,emission a j u q * log (Z q) ∂μ) = ∑ i, a i * cross μ Z (u (j i)) := by
  have hi (i : I) : Integrable (fun q => a i * (u (j i) q * log (Z q))) μ := by
    by_cases he : a i = 0
    · simp [he]
    exact (h.cross_int _ (hl i he)).const_mul _
  unfold emission cross
  simp_rw [sum_mul, mul_assoc]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [integral_const_mul]

theorem Envelope.socket_le (h : Envelope μ p u Z) (j : I → J)
    (hj : Function.Injective j) (ha : ∀ i, 0 ≤ a i) (hone : ∑ i,a i = 1)
    (hl : ∀ i,a i ≠ 0 → p (j i) ≠ 0)
    (hi : ∀ i, Integrable (u (j i)) μ) (ho : ∀ i, ∫ q,u (j i) q ∂μ = 1)
    (hh : Integrable (fun q => cash (emission a j u q)) μ) :
    (∫ q,cash (emission a j u q) ∂μ) + hrow a ≤
      ∑ i,a i * (cross μ Z (u (j i)) - log (p (j i))) := by
  let t (i : I) := log (a i) - log (p (j i))
  have ht (i : I) : Integrable (fun q => a i * u (j i) q * t i) μ :=
    ((hi i).const_mul _).mul_const _
  obtain ⟨hf,hf'⟩ := h.integral_cross j hl
  have hsum := integrable_finsetSum univ (fun i _ => ht i)
  have aux : (∫ q,cash (emission a j u q) ∂μ) ≤
      ∫ q, emission a j u q * log (Z q) + ∑ i, a i * u (j i) q * t i ∂μ := by
    apply integral_mono_ae hh (hf.add hsum)
    filter_upwards [h.rows_le j hj,ae_all_iff.mpr h.nn] with q hq hn
    exact socket_code a (fun i => p (j i)) (fun i => u (j i) q) ha
      (fun i => h.prob _) (fun i => hn _) hl hq
  rw [integral_add hf hsum,hf',integral_finsetSum _ (fun i _ => ht i)] at aux
  simp_rw [integral_mul_const,integral_const_mul,ho,mul_one] at aux
  refine (add_le_add aux le_rfl).trans ?_
  rw [hrow,hone,show cash 1 = 0 by simp [cash],zero_sub,←sum_neg_distrib,
      ←sum_add_distrib,←sum_add_distrib]
  exact le_of_eq (sum_congr rfl fun i _ => by dsimp [t,cash];ring)

#print axioms Envelope.socket_le
end Response.SATModel.ReverseReport.Cavity
end
