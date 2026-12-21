module

public import Response.Regular.SplitKernel
@[expose] public section

open Matrix Finset
open scoped Matrix
noncomputable section
namespace Response.Regular.Split
variable {X I J K L : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq X] [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]

def blend (A : Matrix J J ℝ) (t : Set.Icc (0:ℝ) 1) :=
  (1-t.val) • (1 : Matrix J J ℝ) + t.val • A

omit [Fintype J] in
theorem blend_pos {A : Matrix J J ℝ} (h : A.PosDef) (t : Set.Icc (0:ℝ) 1) :
    (blend A t).PosDef := by
  rcases t.2.1.eq_or_lt with e|a
  · simpa [blend,← e] using (PosDef.one : (1:Matrix J J ℝ).PosDef)
  rcases t.2.2.eq_or_lt with e|b
  · simpa [blend,e] using h
  exact (PosDef.one.smul (sub_pos.mpr b)).add (h.smul a)

omit [Fintype J] [Fintype K] in
theorem blend_cov (A : Matrix J J ℝ) (C : Matrix J K ℝ) (D : Matrix K K ℝ)
    (t : Set.Icc (0:ℝ) 1) :
    fromBlocks (blend A t) (t.val • C) (t.val • C)ᴴ (blend D t) - 1 =
      t.val • (fromBlocks A C Cᴴ D - 1) := by
  rw [conjTranspose_smul,star_trivial,smul_sub]
  have e : fromBlocks (blend A t) (t.val • C) (t.val • Cᴴ) (blend D t) =
      (1-t.val) • (1:Matrix (J ⊕ K) (J ⊕ K) ℝ) + t.val • fromBlocks A C Cᴴ D := by
    rw [← fromBlocks_one]
    ext i j
    cases i <;> cases j <;> simp [blend, Matrix.one_apply]
  rw [e,sub_smul,one_smul]
  abel

theorem shift {A : Matrix J J ℝ} {D : Matrix K K ℝ} (C : Matrix J K ℝ)
    (ha : A.PosDef) (hd : D.IsHermitian)
    (inv : ∀ t : Set.Icc (0:ℝ) 1, (1 - fromBlocks (-1) 0 0 (1:Matrix K K ℝ) *
      (t.val • (fromBlocks A C Cᴴ D - 1))).det ≠ 0) :
    (1+1-D+Cᴴ*A⁻¹*C).PosDef := by
  let z : Set.Icc (0:ℝ) 1 := ⟨0,le_rfl,zero_le_one⟩
  let o : Set.Icc (0:ℝ) 1 := ⟨1,zero_le_one,le_rfl⟩
  let inst : ∀ t, Invertible (blend A t) := fun t => (blend_pos ha t).isUnit.invertible
  have eq (t : Set.Icc (0:ℝ) 1) : (blend D t).IsHermitian := by
    unfold IsHermitian blend
    rw [conjTranspose_add,conjTranspose_smul,conjTranspose_smul,conjTranspose_one,hd.eq,
      star_trivial,star_trivial]
  have h := reversal_margin (blend A) (fun u => u.val • C) (blend D)
    (by unfold blend; fun_prop) (by fun_prop) (by unfold blend; fun_prop)
    (fun t => (blend_pos ha t).isHermitian) eq
    (fun t => by rw [blend_cov]; exact inv t) z (by simp [z]) (by simp [z,blend]) o
  simpa [blend,o] using h

end Response.Regular.Split
