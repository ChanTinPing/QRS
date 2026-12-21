module

public import Response.ER.Endpoints
public import Mathlib.Analysis.Matrix.Order
@[expose] public section
open Real Matrix Filter Set
open scoped Topology
noncomputable section
namespace Response.ER

/-! A dyadic fractional-power comparison including the boundary x=1.
The scalar iteration avoids a generalized binomial series at its radius
of convergence. -/

def stepRoot (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (x + (stepRoot x n)^2)/2

theorem stepRoot_lim {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    Tendsto (stepRoot x) atTop (𝓝 (1 - √(1-x))) := by
  have ht (n : ℕ) : stepRoot x n ∈ Icc (0:ℝ) 1 := by
    induction n with
    | zero => exact ⟨le_rfl,zero_le_one⟩
    | succ n ih =>
      rw [stepRoot]
      constructor
      · nlinarith [hx.1]
      · nlinarith [hx.2,ih.1,ih.2]
  have hm : Monotone (stepRoot x) := by
    apply monotone_nat_of_le_succ
    intro n
    induction n with
    | zero => exact (ht 1).1
    | succ n ih =>
      change (x + stepRoot x n ^ 2) / 2 ≤ (x + stepRoot x (n+1) ^ 2) / 2
      exact div_le_div_of_nonneg_right (add_le_add_right
        (pow_le_pow_left₀ (ht n).1 ih 2) x) (by norm_num)
  have hu : BddAbove (range (stepRoot x)) := ⟨1,by rintro _ ⟨n,rfl⟩; exact (ht n).2⟩
  have h := tendsto_atTop_ciSup hm hu
  let a := ⨆ n, stepRoot x n
  have ha : a ≤ 1 := ciSup_le (fun n => (ht n).2)
  have h' : Tendsto (fun n => stepRoot x (n+1)) atTop (𝓝 ((x+a^2)/2)) :=
    (tendsto_const_nhds.add (h.pow 2)).div_const 2
  have he : a = (x+a^2)/2 := tendsto_nhds_unique (h.comp (tendsto_add_atTop_nat 1)) h'
  have hs : 1-x = (1-a)^2 := by linarith
  rw [hs,sqrt_sq (by linarith : 0 ≤ 1-a),sub_sub_cancel]
  exact h

theorem root_psd {ι : Type} {A : Matrix ι ι ℝ} (ha : A.PosSemidef)
    (hb : ∀ i j, A i j ∈ Icc (0:ℝ) 1) :
    (Matrix.of fun i j => 1 - √(1-A i j)).PosSemidef := by
  let F (n : ℕ) := Matrix.of (fun i j => stepRoot (A i j) n)
  have h (n : ℕ) : (F n).PosSemidef := by
    induction n with
    | zero => exact PosSemidef.zero
    | succ n ih =>
      have he : F (n+1) = (1/2:ℝ) • (A + (F n).hadamard (F n)) := by
        ext i j
        simp only [F,of_apply,stepRoot,Matrix.smul_apply,Matrix.add_apply,hadamard_apply,smul_eq_mul]
        ring
      rw [he]
      exact (ha.add (ih.hadamard ih)).smul (by norm_num)
  have ht : Tendsto F atTop (𝓝 (Matrix.of fun i j => 1 - √(1-A i j))) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => stepRoot_lim (hb i j)
  exact posSemidef_is_closed.mem_of_tendsto ht (Eventually.of_forall h)

def alpha (j : ℕ) := (1/2:ℝ)^j
theorem alpha_pos (j : ℕ) : 0 < alpha j := by unfold alpha; positivity

theorem power_psd {ι : Type} {A : Matrix ι ι ℝ} (ha : A.PosSemidef)
    (hb : ∀ i j, A i j ∈ Icc (0:ℝ) 1) (n : ℕ) :
    (Matrix.of fun i j => 1 - (1-A i j)^(alpha n)).PosSemidef := by
  induction n with
  | zero => simp only [alpha,pow_zero,rpow_one,sub_sub_cancel]; exact ha
  | succ n ih =>
    have h (i j : ι) : 1 - (1-A i j)^(alpha n) ∈ Icc (0:ℝ) 1 := by
      have hx := sub_nonneg.mpr (hb i j).2
      exact ⟨sub_nonneg.mpr (rpow_le_one hx (sub_le_self _ (hb i j).1) (alpha_pos n).le),
        sub_le_self _ (rpow_nonneg hx _)⟩
    have H := root_psd ih h
    simp only [Matrix.of_apply,sub_sub_cancel,sqrt_eq_rpow] at H
    simp only [alpha,pow_succ,rpow_mul (sub_nonneg.mpr (hb _ _).2)]
    exact H
end Response.ER
