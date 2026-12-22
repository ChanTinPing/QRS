module

public import TrueFourCycleEffectiveOccupiedClosedRepeatTrace
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open scoped BigOperators
noncomputable section

theorem effective_consecutive_ordinary_block {X : Type*} (ord : X→Bool)
    (K r : ℕ) (xs : List X)
    (hBad : (xs.filter (fun x=>!ord x)).length≤r)
    (hLen : (r+1)*K≤xs.length) :
    ∃ A B C : List X,xs=A++B++C ∧ B.length=K ∧ ∀ x∈B,ord x=true := by
  classical
  induction r generalizing xs with
  | zero =>
    have hKL : K≤xs.length := by simpa using hLen
    refine ⟨[],xs.take K,xs.drop K,by simp,by simp [List.length_take,min_eq_left hKL],?_⟩
    intro x hx
    have hmem : x∈xs := List.mem_of_mem_take hx
    by_contra hn
    have hBadMem : x∈xs.filter (fun x=>!ord x) := by
      have h : ord x=false := by cases h : ord x <;> simp_all
      simp [List.mem_filter,hmem,h]
    have h := List.length_pos_of_mem hBadMem
    omega
  | succ r ih =>
    have hMul : K≤(r+1+1)*K := Nat.le_mul_of_pos_left K (by omega)
    have hKL : K≤xs.length := hMul.trans hLen
    let ys := xs.take K
    have hys : ys.length=K := by simp [ys,List.length_take,min_eq_left hKL]
    by_cases hGood : ∀ x∈ys,ord x=true
    · exact ⟨[],ys,xs.drop K,by simp [ys],hys,hGood⟩
    · push Not at hGood
      obtain ⟨x,hx,hb⟩ := hGood
      obtain ⟨a,b,hab⟩ := List.append_of_mem hx
      have hA : a.length+1≤K := by
        rw [hab,List.length_append,List.length_cons] at hys
        omega
      let t := b++xs.drop K
      have hdecomp : xs=a++x::t := by
        rw [←List.take_append_drop K xs]
        change ys++xs.drop K=a++x::t
        rw [hab,List.append_assoc,List.cons_append]
      have hBad' : (t.filter (fun x=>!ord x)).length≤r := by
        rw [hdecomp,List.filter_append,List.length_append] at hBad
        have hn : (!ord x)=true := by simp [hb]
        simp only [List.filter_cons,hn,ite_true,List.length_cons] at hBad
        omega
      have hL' : (r+1)*K≤t.length := by
        rw [hdecomp,List.length_append,List.length_cons,Nat.add_mul,one_mul] at hLen
        omega
      obtain ⟨A,B,C,hEq,hB,hOrd⟩ := ih t hBad' hL'
      refine ⟨a++x::A,B,C,?_,hB,hOrd⟩
      rw [hdecomp,hEq]
      simp [List.append_assoc]

#print axioms effective_consecutive_ordinary_block
end
end JSP960.TrueFourCycle

