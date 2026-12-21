module

public import TrueFourCycleEffectiveLinkMixing
public import Mathlib.Tactic.NoncommRing
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- This *relative* flat block is stronger than the coarse C/|I|
bound: it retains the sharper row tolerance, paying the spectral
term only as a residual power. It works for the existing bare
physical matrix with no reversibility renormalization. -/
theorem longInjective_relative_flat_block
    (K R P : Matrix I I ℝ) (c ε L : ℝ) (hc : 0≤c) (hε : 0≤ε) (hL : 1≤L)
    (hEq : K=R+P)
    (hKP : ∀ i j,|(K*P-P) i j|≤ε*c)
    (hPR : ∀ i j,|(P*R) i j|≤ε*c)
    (hA : ∀ i,rowAbs K i≤L) (hR : ∀ j,columnAbs R j≤L)
    (m : ℕ) (i j : I) :
    |(K^(m+1)-R^(m+1)-P) i j|≤2*ε*c*(m:ℝ)*L^m := by
  have hL0 : 0≤L := le_trans zero_le_one hL
  have col (r : ℕ) (j : I) : columnAbs (R^r) j≤L^r := by
    simpa [List.prod_replicate] using
      columnAbs_listProduct_le (fun _ : Unit=>R) (List.replicate r ()) hL
        (fun _=>hR) j
  induction m generalizing i j with
  | zero => simp [hEq]
  | succ m hm =>
    have hStep : K^(m+2)-R^(m+2)-P =
        K*(K^(m+1)-R^(m+1)-P)+(K*P-P)+(P*R^(m+1)) := by
      have HH : K-R=P := by rw [hEq]; abel
      rw [←HH,pow_succ' K (m+1),pow_succ' R (m+1)]
      noncomm_ring
    have hLast : |(P*R^(m+1)) i j|≤ε*c*L^m := by
      rw [pow_succ',←mul_assoc]
      exact (abs_mul_entry_le_column (P*R) (R^m) i j (fun k=>hPR i k)).trans
        (mul_le_mul_of_nonneg_left (col m j) (mul_nonneg hε hc))
    have hFirst := abs_mul_entry_le_row K (K^(m+1)-R^(m+1)-P) i j
      (fun t=>hm t j)
    have hFirst' := hFirst.trans
      (mul_le_mul_of_nonneg_right (hA i) (by positivity : 0≤2*ε*c*(m:ℝ)*L^m))
    rw [hStep,Matrix.add_apply,Matrix.add_apply]
    calc
      _ ≤ |(K*(K^(m+1)-R^(m+1)-P)) i j|+|(K*P-P) i j|+|(P*R^(m+1)) i j| :=
        (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
      _ ≤ L*(2*ε*c*(m:ℝ)*L^m)+ε*c+ε*c*L^m := add_le_add (add_le_add hFirst' (hKP i j)) hLast
      _ ≤ 2*ε*c*((m+1:ℕ):ℝ)*L^(m+1) := by
        have hPow : (1:ℝ)≤L^m := one_le_pow₀ hL
        have h₁ := mul_le_mul_of_nonneg_left hPow (mul_nonneg hε hc)
        have h₂ := mul_le_mul_of_nonneg_right hL (mul_nonneg (mul_nonneg hε hc) (pow_nonneg hL0 m))
        push_cast
        rw [pow_succ]
        nlinarith

end
end JSP960.TrueFourCycle
