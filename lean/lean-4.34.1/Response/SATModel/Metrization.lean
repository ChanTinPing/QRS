module

public import Response.SATModel.Shrink
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
@[expose] public section

/-!
# Moment metrics under the inverse budget

Weak convergence on the closed budget class gives norm convergence.
Conversely, positive diagonal weights detect equality of all moments.
-/

noncomputable section
namespace Response.SATModel.Field
open MeasureTheory Real Filter Finset
open ER (Law UnitInterval)
open scoped RealInnerProductSpace Topology

variable {C : ℝ} {P Q : Law} {w : Weight}

theorem moment_down (P : Law) : Antitone (moment P) := by
  intro i j hij
  apply integral_mono (SAT.compact_int (by fun_prop)) (SAT.compact_int (by fun_prop))
  intro z
  exact pow_le_pow_of_le_one z.property.1 z.property.2 hij

theorem moment_decay (hp : SAT.Regular P) (hc : invMoment P ≤ C) (i : ℕ) :
    moment P (i+1) ≤ C / ((i:ℝ)+1) := by
  apply (le_div_iff₀ (by positivity)).mpr
  have ht : ∑ _j ∈ range (i+1), moment P (i+1) ≤ C := by
    apply le_trans _ (power_budget.mpr ⟨hp,hc⟩ (i+1))
    exact sum_le_sum fun j hj => moment_down P (mem_range.mp hj).le
  simpa [mul_comm] using ht

theorem moment_zero (P : Law) : moment P 0 = 1 := by simp [moment]

theorem vector_faithful (hp : SAT.Regular P) (hq : SAT.Regular Q)
    (he : vector P = vector Q) : P = Q := by
  apply moment_ext
  rintro (_|i)
  · simp only [moment_zero]
  · rw [← vector_coord hp,← vector_coord hq,he]

theorem Weight.size_eq (hw : ∀ i, 0 < w i) {x y : Space}
    (he : w.size (x-y) = 0) : x = y := by
  have ht := norm_eq_zero.mp he
  apply coord_ext
  intro n
  have hc := congrArg (fun v : Space => coord v n) ht
  rw [Weight.coord_mul,coord_sub] at hc
  have hp : 0 < w.root n := Real.sqrt_pos.mpr (hw n)
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show w.root n * (coord x n - coord y n) = 0 by
    simpa only [coord,FunLike.coe_zero,Pi.zero_apply,zero_mul] using hc)).resolve_left hp.ne')

theorem weighted_sum (w : Weight) (x : Space) :
    HasSum (fun i => w i * ((coord x i)^2 / ((i:ℝ)+1))) (w.size x^2) := by
  rw [Weight.size_sq]
  refine (coord_inner x _).congr_fun (fun i => ?_)
  rw [Weight.coord_mul]
  ring

theorem Weight.weak (w : Weight) {ι : Type*} {l : Filter ι} {f : ι → Law}
    (hf : Tendsto f l (𝓝 P)) (hp : SAT.Regular P) (hc : invMoment P ≤ C)
    (he : ∀ᶠ i in l, SAT.Regular (f i) ∧ invMoment (f i) ≤ C) :
    Tendsto (fun i => w.root.mul (vector (f i))) l (𝓝 (w.root.mul (vector P))) := by
  obtain ⟨b,hb⟩ := w.bdd
  let F (μ : Law) (j : ℕ) := w j * ((moment μ (j+1)-moment P (j+1))^2 / ((j:ℝ)+1))
  have hs : Summable (fun n : ℕ => (b*C^2)*(1/((n:ℝ)+1)^2)) := by
    have ht := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr
      (show 1 < 2 by decide))
    simpa using ht.mul_left (b*C^2)
  have hd (j : ℕ) : Tendsto (fun i => F (f i) j) l (𝓝 (F P j)) := by
    apply Tendsto.const_mul
    exact (((moment_tendsto.mp hf _).sub_const _).pow 2).div_const _
  have hu : ∀ᶠ i in l, ∀ j, ‖F (f i) j‖ ≤ (b*C^2)*(1/((j:ℝ)+1)^2) := by
    filter_upwards [he] with i hi j
    have ht : |moment (f i) (j+1) - moment P (j+1)| ≤ C / ((j:ℝ)+1) :=
      abs_sub_le_iff.mpr ⟨(sub_le_self _ (moment_mem _ _).1).trans
        (moment_decay hi.1 hi.2 _),(sub_le_self _ (moment_mem _ _).1).trans
        (moment_decay hp hc _)⟩
    unfold F
    rw [Real.norm_of_nonneg (mul_nonneg (w.nn j) (by positivity))]
    have hh := (div_le_self (sq_nonneg (moment (f i) (j+1) - moment P (j+1)))
      (show (1:ℝ) ≤ j+1 by simp)).trans
      (show _ ≤ (C / ((j:ℝ)+1))^2 by simpa using pow_le_pow_left₀ (abs_nonneg _) ht 2)
    apply (mul_le_mul (hb j) hh (by positivity) ((w.nn j).trans (hb j))).trans
    rw [div_pow]
    exact le_of_eq (by ring)
  have ht := tendsto_tsum_of_dominated_convergence hs hd hu
  have hz : ∑' j, F P j = 0 := by simp [F]
  rw [hz] at ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply (show Tendsto (fun i => √(∑' j,F (f i) j)) l (𝓝 0) by
    simpa using ht.sqrt).congr'
  filter_upwards [he] with i hi
  have hh : ∑' j, F (f i) j = w.size (vector (f i) - vector P)^2 := by
    simpa only [F,coord_sub,vector_coord hi.1,vector_coord hp] using
      (weighted_sum w (vector (f i) - vector P)).tsum_eq
  rw [hh,Real.sqrt_sq (w.size_nonneg _),size,mul_sub]

#print axioms Weight.weak
end Response.SATModel.Field
