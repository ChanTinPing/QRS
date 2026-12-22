module

-- Source only. One prescribed later landing on a constant bare row, in arbitrary Fin positions.
public import TrueFourCycleAdjacentOpenNominatedPayment
public import TrueFourCycleAdjacentOpenFreeMarkedUnion
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators Classical
noncomputable section
variable {I : Type*} [Fintype I]

private theorem adjacent_const_word_cap (A : AdjacentOpenPositiveStep I) (k : ℕ) :
    adjacentPositiveWordCap (List.ofFn (fun _ : Fin k=>A))=A.cap^k := by
  simp [adjacentPositiveWordCap,List.ofFn_const,List.map_replicate,List.prod_replicate]

private theorem adjacent_const_word_native_eq {p q r : ℕ} (A : AdjacentOpenPositiveStep I) :
    Fin.append (fun _ : Fin p=>A) (Fin.append (fun _ : Fin q=>A)
      (Fin.cons A (fun _ : Fin r=>A)))=(fun _ : Fin (p+(q+(r+1)))=>A) := by
  funext i
  cases i using Fin.addCases
  · simp
  · rename_i j
    cases j using Fin.addCases
    · simp
    · rename_i j
      cases j using Fin.cases <;> simp

private theorem adjacent_fixed_static_repeat_of_split
    (A : AdjacentOpenPositiveStep I) (z : I) {d : ℝ} (hd : 0≤d)
    (hE : ∀ x y,A.weight x y≤d) (p q r l : ℕ)
    (hLen : p+(q+(r+1))=l) (i j : Fin (l+1))
    (hi : i.val=p) (hj : j.val=p+q+1) :
    (∑ w : Fin l→I,if (Fin.cons (α:=fun _ : Fin (l+1)=>I) z w) i=(Fin.cons (α:=fun _ : Fin (l+1)=>I) z w) j then
      adjacentPositiveBlockWeight (fun _=>A) z w else 0)≤A.cap^(l-1)*d := by
  subst l
  have hi' : i=⟨p,by clear hi hj i j;omega⟩ := Fin.ext hi
  have hj' : j=⟨p+q+1,by clear hi' hi hj i j;omega⟩ := Fin.ext hj
  rw [hi',hj']
  have H := adjacent_marked_repeat_word_payment (p:=p) (q:=q) (r:=r)
    (fun _=>A) (fun _=>A) A (fun _=>A) z hd hE
  rw [adjacent_const_word_native_eq] at H
  simp only [adjacent_const_word_cap] at H
  refine H.trans_eq ?_
  rw [show p+(q+(r+1))-1=p+q+r by omega,pow_add,pow_add]
  ring

private theorem adjacent_fixed_static_chord_of_split
    (A : AdjacentOpenPositiveStep I) (z : I) (target : I→I→Prop)
    {d : ℝ} (hd : 0≤d)
    (hE : ∀ x u,u≠x→(∑ y : I,if target x y then A.weight u y else 0)≤d)
    (p q r l : ℕ) (hq : 0<q)
    (hLen : p+(q+(r+1))=l) (i j : Fin (l+1))
    (hi : i.val=p) (hj : j.val=p+q+1) :
    (∑ w : Fin l→I,if Function.Injective (Fin.cons (α:=fun _ : Fin (l+1)=>I) z w) ∧
      target ((Fin.cons (α:=fun _ : Fin (l+1)=>I) z w) i) ((Fin.cons (α:=fun _ : Fin (l+1)=>I) z w) j) then
      adjacentPositiveBlockWeight (fun _=>A) z w else 0)≤A.cap^(l-1)*d := by
  subst l
  have hi' : i=⟨p,by clear hi hj i j;omega⟩ := Fin.ext hi
  have hj' : j=⟨p+q+1,by clear hi' hi hj i j;omega⟩ := Fin.ext hj
  rw [hi',hj']
  have H := adjacent_marked_proper_chord_word_payment (p:=p) (q:=q) (r:=r)
    (fun _=>A) (fun _=>A) A (fun _=>A) z target hq hd hE
  rw [adjacent_const_word_native_eq] at H
  simp only [adjacent_const_word_cap] at H
  refine H.trans_eq ?_
  rw [show p+(q+(r+1))-1=p+q+r by omega,pow_add,pow_add]
  ring

/-- Repeats and proper chords cost one row, even if the nominated
last letter falls at a previously special boundary. Once the
short positive bill is homogeneous-dominated, there are no event
tags or clocks to transport. The final endpoint is already free. -/
theorem adjacent_open_static_bad_words {L : ℕ}
    (A : AdjacentOpenPositiveStep I) (z : I) (chord : I→I→Prop)
    {d q : ℝ} (hd : 0≤d) (hq : 0≤q)
    (hEntry : ∀ x y,A.weight x y≤d)
    (hChord : ∀ x u,u≠x→(∑ y : I,if chord x y then A.weight u y else 0)≤q) :
    let F := fun w : Fin L→I=>adjacentPositiveBlockWeight (fun _=>A) z w
    (∑ w,if ¬Function.Injective (Fin.cons (α:=fun _ : Fin (L+1)=>I) z w) then F w else 0)+
    (∑ w,if Function.Injective (Fin.cons (α:=fun _ : Fin (L+1)=>I) z w) ∧ (∃ i j : Fin (L+1),
      i.val+1<j.val ∧ ¬(i.val=0 ∧ j.val=L) ∧ chord ((Fin.cons (α:=fun _ : Fin (L+1)=>I) z w) i) ((Fin.cons (α:=fun _ : Fin (L+1)=>I) z w) j))
      then F w else 0)≤((L+1:ℕ):ℝ)^2*(d+q)*A.cap^(L-1) := by
  intro F
  have hCap := A.cap_nonneg
  have hF (w) : 0≤F w := prod_nonneg fun i _=>(A.weight_nonneg _ _)
  have hR (i j : Fin (L+1)) : (∑ w : Fin L→I,if i<j ∧ (Fin.cons (α:=fun _ : Fin (L+1)=>I) z w) i=(Fin.cons (α:=fun _ : Fin (L+1)=>I) z w) j then
      F w else 0)≤A.cap^(L-1)*d := by
    by_cases h : i<j
    · simp only [h,true_and]
      exact adjacent_fixed_static_repeat_of_split A z hd hEntry i.val (j.val-i.val-1) (L-j.val) L
        (by omega) i j rfl (by omega)
    · simp only [h,false_and,ite_false,sum_const_zero]
      positivity
  have hC (i j : Fin (L+1)) : (∑ w : Fin L→I,if Function.Injective (Fin.cons (α:=fun _ : Fin (L+1)=>I) z w) ∧
      i.val+1<j.val ∧ ¬(i.val=0 ∧ j.val=L) ∧ chord ((Fin.cons (α:=fun _ : Fin (L+1)=>I) z w) i) ((Fin.cons (α:=fun _ : Fin (L+1)=>I) z w) j)
      then F w else 0)≤A.cap^(L-1)*q := by
    by_cases h : i.val+1<j.val
    · refine (sum_le_sum (fun w _=>?_)).trans
        (adjacent_fixed_static_chord_of_split A z chord hq hChord i.val (j.val-i.val-1) (L-j.val) L
          (by omega) (by omega) i j rfl (by omega))
      split
      · rename_i hw
        rw [ite_eq_left ⟨hw.1,hw.2.2.2⟩]
      · exact ite_nonneg (hF w) le_rfl
    · simp only [h,false_and,and_false,ite_false,sum_const_zero]
      positivity
  exact (adjacent_free_word_pair_union (fun w=>Fin.cons (α:=fun _ : Fin (L+1)=>I) z w) F hF chord hR hC).trans_eq (by ring)

#print axioms adjacent_open_static_bad_words
end
end JSP960.TrueFourCycle
