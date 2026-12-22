module

public import TrueFourCycleEffectiveMeetingMatrixRecovered
import Mathlib.Tactic.NoncommRing
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open scoped Classical BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem effective_matrix_mul_entry_relative (A A₀ B B₀ : Matrix I I ℝ) {p q : ℝ}
    (hA : ∀ i j,|A i j|≤p*A₀ i j) (hB : ∀ i j,|B i j|≤q*B₀ i j) (i j : I) :
    |(A*B) i j|≤(p*q)*(A₀*B₀) i j := by
  calc
    _ ≤ ∑ k,|A i k| * |B k j| := effective_matrix_mul_abs_le_sum A B i j
    _ ≤ ∑ k,(p*A₀ i k)*(q*B₀ k j) := Finset.sum_le_sum (fun k _=>
      mul_le_mul (hA i k) (hB k j) (abs_nonneg _) ((abs_nonneg _).trans (hA i k)))
    _ = _ := by rw [Matrix.mul_apply,Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring

set_option maxHeartbeats 1900000 in
theorem effective_positive_word_relative (ls : List (Matrix I I ℝ × Matrix I I ℝ))
    {ε : ℝ}
    (hPos : ∀ p∈ls,∀ i j,0≤p.2 i j)
    (hRel : ∀ p∈ls,∀ i j,|p.1 i j-p.2 i j|≤ε*p.2 i j) :
    let A := (ls.map Prod.fst).prod
    let A₀ := (ls.map Prod.snd).prod
    (∀ i j,0≤A₀ i j) ∧
      (∀ i j,|A i j|≤(1+ε)^ls.length*A₀ i j) ∧
        ∀ i j,|A i j-A₀ i j|≤((1+ε)^ls.length-1)*A₀ i j := by
  induction ls with
  | nil =>
    simp [Matrix.one_apply]
    refine ⟨fun i j=>?_,fun i j=>?_⟩
    · split <;> norm_num
    · split <;> norm_num
  | cons c ls ih =>
    have hc := List.mem_cons_self (a:=c) (l:=ls)
    obtain ⟨hP,hU,hD⟩ := ih (fun p hp=>hPos p (List.mem_cons_of_mem _ hp))
      (fun p hp=>hRel p (List.mem_cons_of_mem _ hp))
    let B := (ls.map Prod.fst).prod
    let B₀ := (ls.map Prod.snd).prod
    let p := (1+ε)^ls.length
    have hcn (i j : I) : 0≤c.2 i j := hPos c hc i j
    have hcu (i j : I) : |c.1 i j|≤(1+ε)*c.2 i j := by
      have H : c.1 i j=(c.1 i j-c.2 i j)+c.2 i j := by ring
      conv_lhs => rw [H]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (hcn i j)]
      exact (add_le_add_left (hRel c hc i j) _).trans_eq (by ring)
    have hP₀ (i j : I) : 0≤(c.2*B₀) i j := by
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg (fun k _=>mul_nonneg (hcn i k) (hP k j))
    change (∀ i j,0≤(c.2*B₀) i j) ∧
      (∀ i j,|(c.1*B) i j|≤(1+ε)^(ls.length+1)*(c.2*B₀) i j) ∧
      (∀ i j,|(c.1*B) i j-(c.2*B₀) i j|≤((1+ε)^(ls.length+1)-1)*(c.2*B₀) i j)
    refine ⟨hP₀,?_,?_⟩
    · intro i j
      rw [pow_succ,mul_comm ((1+ε)^ls.length)]
      exact effective_matrix_mul_entry_relative c.1 c.2 B B₀ hcu hU i j
    · intro i j
      have hE : c.1*B-c.2*B₀=(c.1-c.2)*B+c.2*(B-B₀) := by noncomm_ring
      change |(c.1*B-c.2*B₀) i j|≤_
      rw [hE,Matrix.add_apply]
      have hRelC (i j : I) : |(c.1-c.2) i j|≤ε*c.2 i j := hRel c hc i j
      have hNative (i j : I) : |c.2 i j|≤1*c.2 i j := by rw [abs_of_nonneg (hcn i j),one_mul]
      refine (abs_add_le _ _).trans ((add_le_add
        (effective_matrix_mul_entry_relative (c.1-c.2) c.2 B B₀ hRelC hU i j)
        (effective_matrix_mul_entry_relative c.2 c.2 (B-B₀) B₀ hNative hD i j)).trans_eq ?_)
      rw [pow_succ]
      ring

#print axioms effective_positive_word_relative
end
end JSP960.TrueFourCycle
