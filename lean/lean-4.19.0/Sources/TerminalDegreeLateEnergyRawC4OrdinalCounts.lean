module

public import TerminalDegreeLateEnergyRawC4CenteredIdentity
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem c4Quad_as_consecutive_erases (f : V→V→V→V→ℝ) :
    c4Quad f = ∑ a,∑ b∈univ.erase a,∑ c∈(univ.erase a).erase b,
      ∑ d∈((univ.erase a).erase b).erase c,f a b c d := by
  unfold c4Quad
  apply sum_congr rfl
  intro a _
  calc
    _ = ∑ b∈univ.erase a,∑ c,∑ d,if distinctCycle a b c d then f a b c d else 0 := by
      symm
      apply sum_subset (subset_univ _)
      intro b _ hB
      have h : b=a := by simpa using hB
      subst b
      simp [distinctCycle]
    _ = _ := by
      apply sum_congr rfl
      intro b hb
      have hab : a≠b := (mem_erase.mp hb).1.symm
      calc
        _ = ∑ c∈(univ.erase a).erase b,∑ d,if distinctCycle a b c d then f a b c d else 0 := by
          symm
          apply sum_subset (subset_univ _)
          intro c _ hC
          apply sum_eq_zero
          intro d hd
          rw [ite_eq_right]
          intro hD
          exact hC (by simp [hD.2.1.symm,hD.2.2.2.1.symm])
        _ = _ := by
          apply sum_congr rfl
          intro c hc
          have hac : a≠c := (mem_erase.mp (mem_erase.mp hc).2).1.symm
          have hbc : b≠c := (mem_erase.mp hc).1.symm
          calc
            _ = ∑ d∈((univ.erase a).erase b).erase c,if distinctCycle a b c d then f a b c d else 0 := by
              symm
              apply sum_subset (subset_univ _)
              intro d _ h
              rw [ite_eq_right]
              intro hD
              exact h (by simp [hD.2.2.1.symm,hD.2.2.2.2.1.symm,hD.2.2.2.2.2.symm])
            _ = _ := by
              apply sum_congr rfl
              intro d hd
              have h₁ := mem_erase.mp hd
              have h₂ := mem_erase.mp h₁.2
              have h₃ := mem_erase.mp h₂.2
              rw [ite_eq_left (show distinctCycle a b c d from ⟨hab,hac,h₃.1.symm,hbc,h₂.1.symm,h₁.1.symm⟩)]

theorem c4Quad_const_last {n : ℕ} (hn : Fintype.card V=n) (w : V→V→V→ℝ) :
    c4Quad (fun a b c _=>w a b c) =
      ((n-3:ℕ):ℝ)*(∑ a,∑ b∈univ.erase a,∑ c∈(univ.erase a).erase b,w a b c) := by
  rw [c4Quad_as_consecutive_erases]
  simp only [mul_sum]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b hb
  apply sum_congr rfl; intro c hc
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem hc,card_erase_of_mem hb,
    card_erase_of_mem (mem_univ a),card_univ,hn]
  congr 1

theorem c4Quad_const_last_two {n : ℕ} (hn : Fintype.card V=n) (w : V→V→ℝ) :
    c4Quad (fun a b _ _=>w a b) =
      ((n-3:ℕ):ℝ)*((n-2:ℕ):ℝ)*(∑ a,∑ b∈univ.erase a,w a b) := by
  rw [c4Quad_const_last hn, mul_assoc]
  congr 1
  simp only [mul_sum]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b hb
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem hb,card_erase_of_mem (mem_univ a),card_univ,hn]
  rw [show n-1-1=n-2 by omega]

theorem c4Quad_empty_count (h : 3≤Fintype.card V) :
    let n := (Fintype.card V:ℝ)
    c4Quad (fun _ _ _ _ : V=>1) = n*(n-1)*(n-2)*(n-3) := by
  intro n
  rw [c4Quad_const_last_two (V:=V) rfl]
  have hSum : (∑ a : V,∑ _ ∈univ.erase a,(1:ℝ))=n*(n-1) := by
    have H (a : V) : (∑ _ ∈univ.erase a,(1:ℝ))=n-1 := by
      rw [sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem (mem_univ a),card_univ]
      simp [n,Nat.cast_sub (show 1≤Fintype.card V by omega)]
    simp_rw [H]
    rw [sum_const,nsmul_eq_mul,card_univ]
  rw [hSum,Nat.cast_sub h,Nat.cast_sub (show 2≤Fintype.card V by omega)]
  norm_num
  dsimp [n]
  ring


#print axioms c4Quad_empty_count
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
