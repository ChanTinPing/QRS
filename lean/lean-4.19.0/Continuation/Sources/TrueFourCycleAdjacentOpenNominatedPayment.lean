module

-- Source-only: one exact nominated positive move, with its original predecessor.
public import TrueFourCycleAdjacentOpenNominatedLabels
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators Classical
noncomputable section
variable {I : Type*} [Fintype I]

theorem adjacent_positive_block_envelope {k : ℕ} (A : Fin k→AdjacentOpenPositiveStep I)
    (G : I→ℝ) (z : I) {C : ℝ} (h₀ : ∀ x,0≤G x) (hC : ∀ x,G x≤C) :
    0≤(∑ w : Fin k→I,adjacentPositiveBlockWeight A z w*G (effectiveWalkTarget z w)) ∧
    (∑ w : Fin k→I,adjacentPositiveBlockWeight A z w*G (effectiveWalkTarget z w))≤
      adjacentPositiveWordCap (List.ofFn A)*C := by
  rw [adjacent_positive_block_enum]
  exact adjacent_positive_word_envelope (List.ofFn A) G h₀ hC z

/-- The one prescribed move can use a repeat target, a proper chord
target with distinct old label, or an external fourth-label target.
Any further word restrictions (in particular final endpoint and
injective simple labels) may be discarded only on this positive bill. -/
theorem adjacent_marked_full_word_payment {p q r : ℕ}
    (A : Fin p→AdjacentOpenPositiveStep I) (B : Fin q→AdjacentOpenPositiveStep I)
    (M : AdjacentOpenPositiveStep I) (C : Fin r→AdjacentOpenPositiveStep I)
    (z : I) (E : (Fin (p+(q+(r+1)))→I)→Prop) (G : I→I→I→Prop)
    (hE : ∀ (a : Fin p→I) (b : Fin q→I) (y : I) (w : Fin r→I),
      E (adjacentMarkedBlockEquiv p q r (a,b,y,w)) →
        G (effectiveWalkTarget z a) (effectiveWalkTarget (effectiveWalkTarget z a) b) y)
    {d : ℝ} (_hd : 0≤d)
    (hRow : ∀ x u,(∑ y : I,if G x u y then M.weight u y else 0)≤d) :
    (∑ W : Fin (p+(q+(r+1)))→I, if E W then
      adjacentPositiveBlockWeight (Fin.append A (Fin.append B (Fin.cons M C))) z W else 0) ≤
      adjacentPositiveWordCap (List.ofFn A)*adjacentPositiveWordCap (List.ofFn B)*
        d*adjacentPositiveWordCap (List.ofFn C) := by
  classical
  let P := adjacentPositiveWordCap (List.ofFn C)
  have hP : 0≤P := adjacent_positive_word_cap_nonneg _
  have hC (y : I) :
      0≤(∑ w : Fin r→I,adjacentPositiveBlockWeight C y w) ∧
      (∑ w : Fin r→I,adjacentPositiveBlockWeight C y w)≤P := by
    simpa only [mul_one] using adjacent_positive_block_envelope C (fun _=>1) y
      (fun _=>zero_le_one) (fun _=>le_rfl)
  let F (x u : I) := ∑ y : I,(if G x u y then M.weight u y else 0)*
    (∑ w : Fin r→I,adjacentPositiveBlockWeight C y w)
  have hF₀ (x u : I) : 0≤F x u :=
    sum_nonneg (fun y _=>mul_nonneg (ite_nonneg (M.weight_nonneg u y) le_rfl) (hC y).1)
  have hF (x u : I) : F x u≤d*P := by
    calc
      _≤∑ y : I,(if G x u y then M.weight u y else 0)*P :=
        sum_le_sum (fun y _=>mul_le_mul_of_nonneg_left (hC y).2
          (ite_nonneg (M.weight_nonneg u y) le_rfl))
      _=(∑ y : I,if G x u y then M.weight u y else 0)*P := (sum_mul _ _ _).symm
      _≤d*P := mul_le_mul_of_nonneg_right (hRow x u) hP
  let R (x : I) := ∑ b : Fin q→I,adjacentPositiveBlockWeight B x b*
    F x (effectiveWalkTarget x b)
  have hR (x : I) := adjacent_positive_block_envelope B (F x) x (hF₀ x) (hF x)
  have hUp := (adjacent_positive_block_envelope A R z (fun x=>(hR x).1)
    (fun x=>(hR x).2)).2
  let H (W : Fin (p+(q+(r+1)))→I) := if E W then
    adjacentPositiveBlockWeight (Fin.append A (Fin.append B (Fin.cons M C))) z W else 0
  change (∑ W,H W)≤_
  calc
    _ = ∑ a : Fin p→I,∑ b : Fin q→I,∑ y : I,∑ w : Fin r→I,
        H (adjacentMarkedBlockEquiv p q r (a,b,y,w)) := by
      rw [←Equiv.sum_comp (adjacentMarkedBlockEquiv p q r) H]
      simp only [Fintype.sum_prod_type]
    _≤∑ a : Fin p→I,adjacentPositiveBlockWeight A z a*R (effectiveWalkTarget z a) := by
      apply sum_le_sum
      intro a _
      unfold R
      rw [mul_sum]
      apply sum_le_sum
      intro b _
      unfold F
      rw [mul_sum,mul_sum]
      apply sum_le_sum
      intro y _
      rw [mul_sum,mul_sum,mul_sum]
      apply sum_le_sum
      intro w _
      by_cases hW : E (adjacentMarkedBlockEquiv p q r (a,b,y,w))
      · rw [show H (adjacentMarkedBlockEquiv p q r (a,b,y,w))=
          adjacentPositiveBlockWeight (Fin.append A (Fin.append B (Fin.cons M C)))
            z (Fin.append a (Fin.append b (Fin.cons y w))) by
              unfold H
              rw [ite_eq_left hW,adjacent_marked_block_equiv_apply]]
        rw [ite_eq_left (hE a b y w hW),adjacent_positive_marked_block_weight]
      · unfold H
        rw [ite_eq_right hW]
        exact mul_nonneg (prod_nonneg (fun i _=> (A i).weight_nonneg _ _))
          (mul_nonneg (prod_nonneg (fun i _=>(B i).weight_nonneg _ _))
            (mul_nonneg (ite_nonneg (M.weight_nonneg _ _) le_rfl)
              (prod_nonneg (fun i _=>(C i).weight_nonneg _ _))))
    _≤_ := hUp.trans_eq (by ring)

/-- The repeated target is one actual label, including repeat to the
initial label when p=0. No distinction is required from the predecessor
and no graph regularity is needed for this one-position estimate. -/
theorem adjacent_marked_repeat_word_payment {p q r : ℕ}
    (A : Fin p→AdjacentOpenPositiveStep I) (B : Fin q→AdjacentOpenPositiveStep I)
    (M : AdjacentOpenPositiveStep I) (C : Fin r→AdjacentOpenPositiveStep I)
    (z : I) {d : ℝ} (hd : 0≤d) (hEntry : ∀ x y,M.weight x y≤d) :
    (∑ W : Fin (p+(q+(r+1)))→I,
      if (Fin.cons (α:=fun _ : Fin (p+(q+(r+1))+1)=>I) z W) ⟨p,by omega⟩=(Fin.cons (α:=fun _ : Fin (p+(q+(r+1))+1)=>I) z W) ⟨p+q+1,by omega⟩ then
        adjacentPositiveBlockWeight (Fin.append A (Fin.append B (Fin.cons M C))) z W else 0)≤
      adjacentPositiveWordCap (List.ofFn A)*adjacentPositiveWordCap (List.ofFn B)*
        d*adjacentPositiveWordCap (List.ofFn C) := by
  classical
  refine adjacent_marked_full_word_payment A B M C z _ (fun x _ y=>y=x) ?_ hd ?_
  · intro a b y w hE
    have h := adjacent_marked_block_exact_labels z y a b w
    dsimp only at h
    exact h.2.2.symm.trans (hE.symm.trans h.1)
  · intro x u
    rw [sum_eq_single x]
    · simpa only [ite_eq_left rfl] using! hEntry u x
    · intro y _ hy
      exact ite_eq_right hy
    · simp

/-- Repeats are handled before this clause: only the injective words
can reduce to the physical triple row with different old label. The
nominal closing pair can be omitted by an extra nonnegative filter. -/
theorem adjacent_marked_proper_chord_word_payment {p q r : ℕ}
    (A : Fin p→AdjacentOpenPositiveStep I) (B : Fin q→AdjacentOpenPositiveStep I)
    (M : AdjacentOpenPositiveStep I) (C : Fin r→AdjacentOpenPositiveStep I)
    (z : I) (target : I→I→Prop) (hq : 0<q) {d : ℝ} (hd : 0≤d)
    (hTarget : ∀ x u,u≠x→(∑ y : I,if target x y then M.weight u y else 0)≤d) :
    (∑ W : Fin (p+(q+(r+1)))→I,
      if Function.Injective (Fin.cons (α:=fun _ : Fin (p+(q+(r+1))+1)=>I) z W) ∧
        target ((Fin.cons (α:=fun _ : Fin (p+(q+(r+1))+1)=>I) z W) ⟨p,by omega⟩) ((Fin.cons (α:=fun _ : Fin (p+(q+(r+1))+1)=>I) z W) ⟨p+q+1,by omega⟩) then
          adjacentPositiveBlockWeight (Fin.append A (Fin.append B (Fin.cons M C))) z W else 0)≤
      adjacentPositiveWordCap (List.ofFn A)*adjacentPositiveWordCap (List.ofFn B)*
        d*adjacentPositiveWordCap (List.ofFn C) := by
  classical
  let E (W : Fin (p+(q+(r+1)))→I) := Function.Injective (Fin.cons (α:=fun _ : Fin (p+(q+(r+1))+1)=>I) z W) ∧
        target ((Fin.cons (α:=fun _ : Fin (p+(q+(r+1))+1)=>I) z W) ⟨p,by omega⟩) ((Fin.cons (α:=fun _ : Fin (p+(q+(r+1))+1)=>I) z W) ⟨p+q+1,by omega⟩)
  refine le_of_eq_of_le ?_ (adjacent_marked_full_word_payment A B M C z E
    (fun x u y=>u≠x ∧ target x y) ?_ hd ?_)
  · refine Finset.sum_congr rfl fun W _=>?_
    by_cases hW : E W
    · rw [ite_eq_left hW,ite_eq_left hW]
    · rw [ite_eq_right hW,ite_eq_right hW]
  · intro a b y w hE
    have h := adjacent_marked_block_exact_labels z y a b w
    dsimp only at h
    refine ⟨adjacent_injective_marked_predecessor_distinct z y a b w hq hE.1,?_⟩
    rw [←h.2.2,←h.1]
    exact hE.2
  · intro x u
    by_cases h : u≠x
    · refine le_of_eq_of_le ?_ (hTarget x u h)
      refine Finset.sum_congr rfl fun y _=>?_
      by_cases hy : target x y
      · rw [ite_eq_left (show u≠x ∧ target x y from ⟨h,hy⟩),ite_eq_left hy]
      · rw [ite_eq_right (show ¬(u≠x ∧ target x y) from fun H=>hy H.2),ite_eq_right hy]
    · simp only [h,false_and,ite_false,sum_const_zero]
      exact hd

#print axioms adjacent_marked_repeat_word_payment
#print axioms adjacent_marked_proper_chord_word_payment
#print axioms adjacent_marked_full_word_payment
end
end JSP960.TrueFourCycle
