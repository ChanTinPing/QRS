module

public import TrueFourCycleEffectiveSignedWordRelative
import Mathlib.Tactic.Linarith
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open scoped Classical BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem effective_relative_entry_rebase {A W ρ : ℝ}
    (hA : 0≤A) (hρ : 0≤ρ) (hρ₁ : ρ≤1/2) (hW : |W-A|≤ρ*A) :
    0≤W ∧ |A-W|≤2*ρ*W := by
  have h₁ := (abs_le.mp hW).1
  have H : A≤2*W := by
    nlinarith only [h₁,mul_le_mul_of_nonneg_right hρ₁ hA]
  refine ⟨by linarith only [hA,H],?_⟩
  rw [abs_sub_comm]
  exact hW.trans ((mul_le_mul_of_nonneg_left H hρ).trans_eq (by ring))

theorem effective_flat_words_rebase (A : Matrix I I ℝ) (W : ℝ→Matrix I I ℝ)
    (ts : List ℝ) {ρ d : ℝ} (hρ : 0≤ρ) (hρ₁ : ρ≤1/2)
    (hA : ∀ i j,0≤A i j)
    (hW : ∀ t∈ts,∀ i j,|W t i j-A i j|≤ρ*A i j)
    (hFlat : ∀ i j,|(ts.map W).prod i j|≤d) :
    (∀ i j,|(A^ts.length) i j|≤(1+2*ρ)^ts.length*d) ∧
      ∀ i j,|(ts.map W).prod i j-(A^ts.length) i j|≤((1+2*ρ)^ts.length-1)*d := by
  let seq := ts.map (fun t=>(A,W t))
  have H := effective_positive_word_relative seq (ε:=2*ρ)
    (fun c hc i j=>by
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
      exact (effective_relative_entry_rebase (hA i j) hρ hρ₁ (hW t ht i j)).1)
    (fun c hc i j=>by
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
      exact (effective_relative_entry_rebase (hA i j) hρ hρ₁ (hW t ht i j)).2)
  have hLen : seq.length=ts.length := List.length_map _
  have hSnd : (seq.map Prod.snd).prod=(ts.map W).prod := by simp [seq,List.map_map,Function.comp_def]
  have hFst : (seq.map Prod.fst).prod=A^ts.length := by
    simp [seq,List.map_map,Function.comp_def,List.map_const',List.prod_replicate]
  have hD₀ : 0≤(1+2*ρ)^ts.length-1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
  have hU (i j : I) : (ts.map W).prod i j≤d := (le_abs_self _).trans (hFlat i j)
  refine ⟨fun i j=>?_,fun i j=>?_⟩
  · have h := (H.2.1 i j)
    change |(seq.map Prod.fst).prod i j|≤(1+2*ρ)^seq.length*(seq.map Prod.snd).prod i j at h
    rw [hLen,hFst,hSnd] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hU i j) (by positivity))
  · have h := (H.2.2 i j)
    change |(seq.map Prod.fst).prod i j-(seq.map Prod.snd).prod i j|≤
      ((1+2*ρ)^seq.length-1)*(seq.map Prod.snd).prod i j at h
    rw [hLen,hFst,hSnd,abs_sub_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hU i j) hD₀)

#print axioms effective_flat_words_rebase
end
end JSP960.TrueFourCycle
