module

public import SATMidSymmetric
public import Mathlib.Analysis.InnerProductSpace.Adjoint
@[expose] public section

/-! On a total family of tests, bounded diagonal coefficients of the powers
of a symmetric operator suffice. This avoids any spectral integration. -/

noncomputable section
namespace Response.SATSign.Middle
open Set
open scoped RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (T : H →L[ℝ] H)

private theorem iter_add (n : ℕ) (x y : H) :
    T^[n] (x+y) = T^[n] x + T^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,map_add]

private theorem iter_smul (n : ℕ) (c : ℝ) (x : H) :
    T^[n] (c • x) = c • T^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,map_smul]

def stableOrbit : Submodule ℝ H where
  carrier := {x | ∃ C : ℝ, ∀ n : ℕ, ‖T^[n] x‖ ≤ C}
  zero_mem' := by
    refine ⟨0,fun n => ?_⟩
    have hh := iter_smul T n 0 0
    simp only [zero_smul] at hh
    exact (congrArg norm hh).trans_le norm_zero.le
  add_mem' := by
    rintro x y ⟨C,hC⟩ ⟨D,hD⟩
    refine ⟨C+D,fun n => ?_⟩
    rw [iter_add]
    exact (norm_add_le _ _).trans (add_le_add (hC n) (hD n))
  smul_mem' := by
    rintro c x ⟨C,hC⟩
    refine ⟨‖c‖*C,fun n => ?_⟩
    rw [iter_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _)

variable {T}

theorem stable_of_inner (hs : ∀ x y, ⟪T x,y⟫ = ⟪x,T y⟫) (z : H) (C : ℝ)
    (h : ∀ n, |⟪T^[n] z,z⟫| ≤ C) : z ∈ stableOrbit T := by
  have hh (n : ℕ) (x y : H) : ⟪T^[n] x,y⟫ = ⟪x,T^[n] y⟫ := by
    induction n generalizing x y with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',hs,ih,Function.iterate_succ_apply]
  refine ⟨Real.sqrt C,fun n => ?_⟩
  apply Real.le_sqrt_of_sq_le
  rw [← real_inner_self_eq_norm_sq,← hh,← Function.iterate_add_apply]
  exact (le_abs_self _).trans (h _)

theorem stable_contract (hs : ∀ x y, ⟪T x,y⟫ = ⟪x,T y⟫)
    {z : H} (hz : z ∈ (stableOrbit T).topologicalClosure) : ‖T z‖ ≤ ‖z‖ := by
  suffices h : (stableOrbit T : Set H) ⊆ {x | ‖T x‖ ≤ ‖x‖} from
    closure_minimal h (isClosed_le (by fun_prop) continuous_norm) hz
  rintro x ⟨C,hC⟩
  have hp := add_pos_of_nonneg_of_pos ((norm_nonneg _).trans (hC 0)) zero_lt_one
  let r := (C+1)⁻¹
  let S := Set.range (fun n : ℕ => T^[n] (r • x))
  have hstep (y) (hy : y ∈ S) : T y ∈ S := by
    obtain ⟨n,rfl⟩ := hy
    exact ⟨n+1,Function.iterate_succ_apply' _ _ _⟩
  have hbound (y) (hy : y ∈ S) : ‖y‖ ≤ 1 := by
    obtain ⟨n,rfl⟩ := hy
    change ‖T^[n] ((C+1)⁻¹ • x)‖ ≤ 1
    rw [iter_smul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_le_iff₀ hp,mul_one]
    exact (hC n).trans (le_add_of_nonneg_right zero_le_one)
  have h₁ := symmetric_packet id T S hs
    (fun y hy => subset_closure ⟨T y,hstep y hy,rfl⟩)
    (fun y hy => hbound _ (hstep y hy)) (x := r • x) ⟨0,rfl⟩
  rw [id,map_smul,norm_smul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le] at h₁
  exact le_of_mul_le_mul_left h₁ (inv_pos.mpr hp)

end Response.SATSign.Middle
