module

public import Response.ER.Feature
@[expose] public section
open Matrix Finset Real Set
noncomputable section
namespace Response.ER

/-! A cut can carry an unnormalised mass and a matrix. This construction
does not divide by the mass of an empty branch. It allows the two
diagonal blocks to be upper estimates and the cross block to be a
lower estimate of the actual updated mass. -/

variable {ι : Type}

structure Cut (ι : Type) where
  mass : ℝ
  loss : Matrix ι ι ℝ
  nonneg : 0 ≤ mass
  positive : loss.PosSemidef
  bounds : ∀ i j, loss i j ∈ Icc (0:ℝ) mass

namespace Cut

def after (C : Cut ι) (i j : ι) := C.mass - C.loss i j

theorem after_mem (C : Cut ι) (i j : ι) : C.after i j ∈ Icc (0:ℝ) C.mass :=
  ⟨sub_nonneg.mpr (C.bounds i j).2,sub_le_self _ (C.bounds i j).1⟩

def zero : Cut ι where
  mass := 0
  loss := 0
  nonneg := le_rfl
  positive := PosSemidef.zero
  bounds _ _ := ⟨le_rfl,le_rfl⟩

def join (C D : Cut ι) : Cut ι where
  mass := C.mass + D.mass
  loss := C.loss + D.loss
  nonneg := add_nonneg C.nonneg D.nonneg
  positive := C.positive.add D.positive
  bounds i j := ⟨add_nonneg (C.bounds i j).1 (D.bounds i j).1,
    add_le_add (C.bounds i j).2 (D.bounds i j).2⟩

def scale (C : Cut ι) (a : ℝ) (ha : 0 ≤ a) : Cut ι where
  mass := a * C.mass
  loss := a • C.loss
  nonneg := mul_nonneg ha C.nonneg
  positive := C.positive.smul ha
  bounds i j := ⟨mul_nonneg ha (C.bounds i j).1,mul_le_mul_of_nonneg_left (C.bounds i j).2 ha⟩

def raise (C : Cut ι) (n : ℕ) : Cut ι where
  mass := C.mass^(alpha n)
  loss := Matrix.of fun i j => C.mass^(alpha n) - (C.after i j)^(alpha n)
  nonneg := rpow_nonneg C.nonneg _
  positive := by
    rcases C.nonneg.eq_or_lt with h|h
    · have he (i j : ι) := le_antisymm ((C.after_mem i j).2.trans h.ge) (C.after_mem i j).1
      simp only [he,← h,sub_self]
      exact PosSemidef.zero
    let A : Matrix ι ι ℝ := C.mass⁻¹ • C.loss
    have hb (i j) : A i j ∈ Icc (0:ℝ) 1 := by
      simp only [A,Matrix.smul_apply,smul_eq_mul,← div_eq_inv_mul]
      exact ⟨div_nonneg (C.bounds i j).1 h.le,(div_le_one h).mpr (C.bounds i j).2⟩
    have H := (power_psd (show A.PosSemidef from C.positive.smul (by positivity)) hb n).smul
      (rpow_nonneg h.le (alpha n))
    convert H using 1
    ext i j
    have he : C.after i j = C.mass * (1-A i j) := by
      simp only [after,A,Matrix.smul_apply,smul_eq_mul,mul_sub,mul_one,← mul_assoc,
        mul_inv_cancel₀ h.ne',one_mul]
    simp only [Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,he,
      mul_rpow h.le (sub_nonneg.mpr (hb i j).2)]
    ring
  bounds i j := ⟨sub_nonneg.mpr (rpow_le_rpow (C.after_mem i j).1 (C.after_mem i j).2
    (alpha_pos n).le),sub_le_self _ (rpow_nonneg (C.after_mem i j).1 _)⟩

theorem after_raise (C : Cut ι) (n : ℕ) (i j : ι) :
    (C.raise n).after i j = (C.after i j)^(alpha n) := by simp [after,raise]

variable {Γ : Type}

def pool (s : Finset Γ) (w : Γ → ℝ) (hw : ∀ i, 0 ≤ w i) (C : Γ → Cut ι) :
    Cut ι where
  mass := ∑ a ∈ s, w a * (C a).mass
  loss := ∑ a ∈ s, w a • (C a).loss
  nonneg := sum_nonneg fun a _ => mul_nonneg (hw a) (C a).nonneg
  positive := by
    classical
    induction s using Finset.induction_on with
    | empty => rw [sum_empty]; exact PosSemidef.zero
    | @insert a s ha ih =>
      rw [sum_insert ha]
      exact ((C a).positive.smul (hw a)).add ih
  bounds i j := by
    rw [Matrix.sum_apply]
    exact ⟨sum_nonneg fun a _ => mul_nonneg (hw a) ((C a).bounds i j).1,
      sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ((C a).bounds i j).2 (hw a)⟩

theorem after_pool (s : Finset Γ) (w : Γ → ℝ) (hw : ∀ i, 0 ≤ w i) (C : Γ → Cut ι)
    (i j : ι) : (pool s w hw C).after i j = ∑ a ∈ s, w a * (C a).after i j := by
  simp only [pool,after,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_sub,sum_sub_distrib]

/-- The signed comparison applies again after any number of such cuts. -/
theorem compare [Fintype ι] (C : Cut ι) (p r : ι → ℝ)
    (hp : ∑ i, p i = 1) (hr : ∑ i, r i = 1) :
    let B := Matrix.of (fun i j => C.after i j)
    pairTest B p p + pairTest B r r ≤ 2 * pairTest B p r := by
  have hs (i j : ι) : C.loss i j = C.loss j i := by simpa using (C.positive.isHermitian.apply i j).symm
  have H : 0 ≤ pairTest C.loss (p-r) (p-r) := by
    simpa [dotProduct,mulVec,pairTest,mul_comm] using C.positive.dotProduct_mulVec_nonneg (p-r)
  have sub (a b c : ι → ℝ) :
      pairTest C.loss (a-b) c = pairTest C.loss a c - pairTest C.loss b c := by
    simp only [pairTest,Pi.sub_apply,sub_mul,sum_sub_distrib]
  rw [sub,pair_symm hs p (p-r),pair_symm hs r (p-r),sub,sub,pair_symm hs r p] at H
  have eq (a b : ι → ℝ) (h₁ : ∑ i, a i = 1) (h₂ : ∑ i, b i = 1) :
      pairTest (Matrix.of C.after) a b = C.mass - pairTest C.loss a b := by
    simp only [pairTest,Matrix.of_apply,after,mul_sub,sum_sub_distrib,← sum_mul,h₁,h₂,one_mul]
  change pairTest (Matrix.of C.after) p p + pairTest (Matrix.of C.after) r r ≤
    2 * pairTest (Matrix.of C.after) p r
  rw [eq p p hp hp,eq r r hr hr,eq p r hp hr]
  linarith

/-- A concrete input to the hierarchy. Scalar mass and forced-colour
Gram entries are computed before conditioning, even for dead leaves. -/
def colouring {V I Ω : Type} [Fintype V] [Fintype I] [Fintype Ω] {k : ℕ} (hk : 2 ≤ k)
    {w : Ω → ℝ} (hw : ∀ o, 0 ≤ w o) (s : Ω → Solutions V k) (u : I → UnitInterval) :
    Cut (V ⊕ I) where
  mass := average w s survives
  loss := kernel w s u
  nonneg := sum_nonneg fun o _ => mul_nonneg (hw o) (survives_mem _).1
  positive := kernel_psd hw s u
  bounds := kernel_mem hk hw s u

end Cut
end Response.ER
