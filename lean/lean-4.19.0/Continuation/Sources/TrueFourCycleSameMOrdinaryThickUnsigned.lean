module

public import TrueFourCycleSameMOrdinaryThickAdjacencyCosts
public import TrueFourCycleSameMOrdinaryThickGramRates
@[expose] public section

/-! Source-only unsigned score ceiling used ONLY to pay the p⁻⁴
rescaling correction; it does not bound the signed initial score. -/
namespace JSP960.TrueFourCycle
open Finset Real JSP960.BookPrivateCavity.SameM
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem ordinary_abs_c4_frobenius_upper (A S : V→V→ℝ)
    (hA : ∀ i j, |A i j|≤S i j) (hS : ∀ i j,S i j=S j i) :
    |8*signedC4 A|≤∑ i,∑ j,(signedSquare S i j)^2 := by
  have h0 (i j : V) : 0≤S i j := (abs_nonneg _).trans (hA i j)
  have hEq : 8*signedC4 A=cycleFold (cycleWeight A) := by
    change 8*(cycleFold (cycleWeight A)/8)=_
    ring
  have hSym (i j : V) : signedSquare S i j=signedSquare S j i := by
    unfold signedSquare
    apply sum_congr rfl
    intro x _
    rw [hS j x,hS x i,mul_comm]
  rw [hEq]
  refine (cycleFold_abs _).trans ?_
  calc
    _ ≤ cycleFold (cycleWeight S) := by
      apply cycleFold_mono
      intro i j k l
      unfold cycleWeight
      simp only [abs_mul]
      have H1 := mul_le_mul (hA i j) (hA j k) (abs_nonneg _) (h0 i j)
      have H2 := mul_le_mul H1 (hA k l) (abs_nonneg _) (mul_nonneg (h0 i j) (h0 j k))
      exact mul_le_mul H2 (hA l i) (abs_nonneg _)
        (mul_nonneg (mul_nonneg (h0 i j) (h0 j k)) (h0 k l))
    _ ≤ ∑ i,∑ j,∑ k,∑ l,cycleWeight S i j k l := by
      unfold cycleFold
      refine sum_le_sum fun i _=>sum_le_sum fun j _=>sum_le_sum fun k _=>sum_le_sum fun l _=>?_
      split
      · exact le_rfl
      · unfold cycleWeight
        exact mul_nonneg (mul_nonneg (mul_nonneg (h0 i j) (h0 j k)) (h0 k l)) (h0 l i)
    _ = ∑ i,∑ k,signedSquare S i k*signedSquare S k i := by
      unfold cycleWeight signedSquare
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      simp only [mul_sum,sum_mul]
      exact sum_congr rfl fun j _=>sum_congr rfl fun l _=>by
        rw [hS i l,hS l k,hS k j,hS j i]
        ring
    _ = _ := by simp only [hSym,pow_two]

theorem ordinary_thick_unsigned_box {V : Type*} [Fintype V] [DecidableEq V]
    (W : V→V→ℝ) (p : ℝ) (hp : p∈Set.Icc 0 (1:ℝ))
    (hw : ∀ i j,W i j=0 ∨ W i j=1) (hSym : ∀ i j,W i j=W j i) :
    let N := (Fintype.card V:ℝ)
    let d := N*p
    let h := N*p^2
    1≤h →
    (∀ i,∑ j,W i j≤3*d) →
    (∀ i j,i≠j → signedSquare W i j≤2*h) →
    |signedC4 (signedCenter W p)|≤256*N^2*h^2 := by
  intro N d h hh hRow hC
  let S (i j : V) := W i j+p
  have h0 (i j : V) : 0≤W i j ∧ W i j≤1 := by rcases hw i j with H|H <;> simp [H]
  have hS (i j : V) : 0≤S i j := add_nonneg (h0 i j).1 hp.1
  have hSup (i j : V) : |signedCenter W p i j|≤S i j := by
    by_cases H : i=j
    · subst j
      simpa only [signedCenter,ite_true,sub_self,sub_zero,abs_of_nonneg (h0 i i).1,S] using
        (le_add_of_nonneg_right hp.1 : W i i≤W i i+p)
    · rw [signedCenter,ite_eq_right H,sub_zero]
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (h0 i j).1,abs_of_nonneg hp.1])
  obtain ⟨hR,hOff,_⟩ := ordinary_supported_envelope_rows W 1 p (3*d) (2*h) (by norm_num) hp.1 h0 hSym hRow hC
  have hRs (i : V) : ∑ j,S i j≤4*d := by
    have H := hR i
    simp only [one_mul] at H
    exact H.trans_eq (by unfold d N; ring)
  have hOff' (i j : V) (hij : i≠j) : |signedSquare S i j|≤9*h := by
    have hS0 : 0≤signedSquare S i j := sum_nonneg fun k _=>mul_nonneg (hS i k) (hS k j)
    rw [abs_of_nonneg hS0]
    have H := hOff i j hij
    simp only [one_mul,one_pow,mul_one] at H
    change signedSquare S i j≤2*h+2*p*(3*d)+N*p^2 at H
    exact H.trans_eq (by unfold d h; ring)
  have hDiag (i : V) : |signedSquare S i i|≤8*d := by
    have H : |signedSquare S i i|=∑ j,(S i j)^2 := by
      have hS0 : 0≤signedSquare S i i := sum_nonneg fun k _=>mul_nonneg (hS i k) (hS k i)
      rw [abs_of_nonneg hS0]
      exact sum_congr rfl fun j _=>by unfold S; rw [hSym j i,pow_two]
    rw [H]
    have hX (j : V) : S i j≤2 := by unfold S; linarith only [(h0 i j).2,hp.2]
    calc
      _ ≤ ∑ j,2*S i j := sum_le_sum (fun j _=>by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hX j) (hS i j))
      _ = 2*(∑ j,S i j) := by rw [mul_sum]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hRs i) (by norm_num)).trans_eq (by ring)
  have hd0 : 0≤d := mul_nonneg (Nat.cast_nonneg _) hp.1
  have hh0 : 0≤h := le_trans zero_le_one hh
  have hGram := (ordinary_thick_occupied_kernel_caps S (fun _ : V=>∅) 0 (9*h) (8*d)
    (mul_nonneg (by norm_num) hd0) (mul_nonneg (by norm_num) hh0)
    (fun _=>by simp) hDiag hOff').2
  rw [sum_comm] at hGram
  have hB := (ordinary_abs_c4_frobenius_upper _ S hSup (fun i j=>by unfold S; rw [hSym i j])).trans hGram
  have hId : N*(8*d)^2+N^2*(9*h)^2≤145*N^2*h^2 := by
    have hDh : d^2=N*h := by unfold d h; ring
    have H : N*(8*d)^2+N^2*(9*h)^2=64*N^2*h+81*N^2*h^2 := by
      rw [mul_pow,hDh]
      ring
    rw [H]
    nlinarith only [mul_nonneg (show 0≤N^2*h by positivity) (sub_nonneg.mpr hh)]
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8)] at hB
  nlinarith only [hB,hId,show 0≤N^2*h^2 by positivity]

#print axioms ordinary_thick_unsigned_box
end
end JSP960.TrueFourCycle
