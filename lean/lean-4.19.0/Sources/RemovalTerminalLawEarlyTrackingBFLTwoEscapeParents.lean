module

public import RemovalTerminalLawEarlyTrackingBFLTwoEscapeGain
@[expose] public section

namespace JSP960.RemovalTerminalLaw

theorem bfl_nondefect_pred (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (t : LadderState) (ht : ladderRun emptyLadder w=some t)
    (hB : BFLBoundedWord M w) (v : ℕ) (hv : 2≤v) (hvt : v≤t.last)
    (hn : v∉bflDefectRows w) :
    olderLadderPred? w v=some (bflOldPred w v) := by
  cases H : olderLadderPred? w v with
  | none => exact (hn ((bflDefectRows_mem w v).mpr
      ⟨hv,(bfl_marked_incoming M hM w t ht hB v hv hvt).2.1.mp H⟩)).elim
  | some x => simp [bflOldPred,H]

theorem bfl_nondefect_next (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (t : LadderState) (ht : ladderRun emptyLadder w=some t)
    (hB : BFLBoundedWord M w) (v : ℕ) (hv : 2≤v) (hvt : v<t.last)
    (hn : v+1∉bflDefectRows w) :
    bflOldPred w (v+1)=bflOldPred w v ∨ bflOldPred w (v+1)=v-1 := by
  have hl := (ladder_count_exponents t w ht).1
  have H := bfl_marked_step M hM w hB v (by omega) (by omega)
  have H' := bfl_nondefect_pred M hM w t ht hB (v+1) (by omega) (by omega) hn
  rw [H'] at H
  have hi : v-1<w.length := by omega
  cases hletter : w[v-1] with
  | escape => simp [hletter] at H
  | one => exact Or.inr (by simpa [hletter] using H)
  | zero =>
    left
    have hh := congrArg (fun x : Option ℕ => x.getD 0) H
    simpa [hletter,bflOldPred] using hh

theorem bfl_escape_next_parents (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (hB : BFLBoundedWord M w) (a : ℕ) (ha : 2≤a)
    (he : w[a-2]?=some .escape) (hal : a≤w.length) (hne : w[a-1]?≠some .escape) :
    olderLadderPred? w (a+1)=some (a-1) ∧
    (a+1≤w.length → olderLadderPred? w (a+2)=some a) := by
  have hi : a-2<w.length := by omega
  have hg : w[a-2]=.escape := by simpa [List.getElem?_eq_getElem hi] using he
  have h₁ : (a-2)+1=a-1 := by omega
  have h₂ : (a-2)+2=a := by omega
  have hlt : a-1<w.length := by omega
  have hh : w[a-1]≠.escape := by simpa [List.getElem?_eq_getElem hlt] using hne
  have hn : w[a-2+1]'(by omega)≠.escape := by simpa only [h₁] using hh
  obtain ⟨hs,hs'⟩ := bfl_escape_next_nondefect M w hB (a-2) hi hg (by omega) hn
  have hfirst : w[a-1]=.one := by simpa only [h₁] using hs
  refine ⟨by rw [bfl_marked_step M hM w hB a (by omega) hal,hfirst],?_⟩
  intro H
  have hx := hs' (by omega)
  have hsecond : w[a]'(by omega)=.one := by simpa only [h₂] using hx
  have H' := bfl_marked_step M hM w hB (a+1) (by omega) H
  simpa only [show a+1-1=a by omega,hsecond] using H'

theorem bfl_escape_later_parent_ge (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (t : LadderState) (ht : ladderRun emptyLadder w=some t) (hB : BFLBoundedWord M w)
    (a : ℕ) (ha : 2≤a) (he : w[a-2]?=some .escape)
    (v : ℕ) (hv : a+2≤v) (hvt : v≤t.last)
    (x : ℕ) (hx : olderLadderPred? w v=some x) : a≤x := by
  have hl := (ladder_count_exponents t w ht).1
  by_cases hnext : w[a-1]?=some .escape
  · have hE := (bfl_marked_incoming M hM w t ht hB v (by omega) hvt).1 x |>.mpr (Or.inr hx)
    have hcut := bfl_marked_cut w t ht (a+1) (by omega)
      (by simpa only [show a+1-2=a-1 by omega] using hnext) x v hE (by omega)
    omega
  induction v using Nat.strong_induction_on generalizing x with
  | ind v ih =>
    by_cases H : v=a+2
    · subst v
      have hh := (bfl_escape_next_parents M hM w hB a ha he (by omega) hnext).2 (by omega)
      rw [hh,Option.some.injEq] at hx
      omega
    · let u := v-1
      have hu : u+1=v := by dsimp [u]; omega
      have hb : u≤w.length := by omega
      have H' := bfl_marked_step M hM w hB u (by omega) hb
      rw [hu,hx] at H'
      have hi : u-1<w.length := by omega
      cases hc : w[u-1] with
      | escape => simp [hc] at H'
      | one => simp [hc] at H'; omega
      | zero => exact ih u (by omega) (by omega) (by omega) x (by simpa [hc] using H'.symm)

theorem bfl_escape_overjump_is_hinge (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (t : LadderState) (ht : ladderRun emptyLadder w=some t) (hB : BFLBoundedWord M w)
    (a e b x : ℕ) (ha : 2≤a) (hae : a≤e) (heb : e<b) (hb : b≤t.last)
    (he : w[e-2]?=some .escape) (hx : olderLadderPred? w b=some x) (hxa : x<a) :
    e=a ∧ b=a+1 ∧ x=a-1 := by
  have hE := (bfl_marked_incoming M hM w t ht hB b (by omega) hb).1 x |>.mpr (Or.inr hx)
  have hc := bfl_marked_cut w t ht e (by omega) he x b hE heb.le
  have hae' : e=a := by omega
  subst e
  have HH : b=a+1 := by
    apply Classical.byContradiction
    intro hh
    have H := bfl_escape_later_parent_ge M hM w t ht hB a ha he b (by omega) hb x hx
    omega
  exact ⟨rfl,HH,by omega⟩

end JSP960.RemovalTerminalLaw
