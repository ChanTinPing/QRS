module

public import RemovalTerminalLawEarlyTrackingBFLMarkedGap
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants

private theorem take_two_split (w : List LadderLetter) (i : ℕ)
    (hi : i<w.length) (hi' : i+1<w.length) :
    w.take (i+2)=w.take i++[w[i],w[i+1]] := by
  rw [List.take_succ_eq_append_getElem hi',
    List.take_succ_eq_append_getElem hi]
  simp only [List.append_assoc,List.cons_append,List.nil_append]

private theorem take_three_split (w : List LadderLetter) (i : ℕ)
    (hi : i<w.length) (hi' : i+1<w.length) (hi'' : i+2<w.length) :
    w.take (i+3)=w.take i++[w[i],w[i+1],w[i+2]] := by
  rw [show i+3=(i+2)+1 by omega,List.take_succ_eq_append_getElem hi'',
    take_two_split w i hi hi']
  simp only [List.append_assoc,List.cons_append,List.nil_append]

/-- After the only escape, one or two available successor letters must be one. -/
theorem bfl_oneescape_next (M : ℕ) (w : List LadderLetter) (hB : BFLBoundedWord M w)
    (hcount : escapeCount w=1) (i : ℕ) (hi : i<w.length) (he : w[i]=.escape) :
    (∀ h : i+1<w.length,w[i+1]=.one) ∧
    (∀ h : i+2<w.length,w[i+2]=.one) := by
  have first (h : i+1<w.length) : w[i+1]=.one := by
    have hs := take_two_split w i hi h
    rw [he] at hs
    have hw : w=w.take i++[.escape,w[i+1]]++w.drop (i+2) := by
      rw [←hs,List.take_append_drop]
    cases hc : w[i+1] with
    | one => rfl
    | zero =>
      exact (hB.1.2.2.1 ⟨w.take i,w.drop (i+2),by simpa only [hc] using hw⟩).elim
    | escape =>
      rw [hw,escapeCount_append,escapeCount_append] at hcount
      simp [escapeCount,hc] at hcount
      omega
  refine ⟨first,?_⟩
  intro h
  have hm : i+1<w.length := by omega
  have hs := take_three_split w i hi hm h
  rw [he,first hm] at hs
  have hw : w=w.take i++[.escape,.one,w[i+2]]++w.drop (i+3) := by
    rw [←hs,List.take_append_drop]
  cases hc : w[i+2] with
  | one => rfl
  | zero =>
    exact (hB.1.2.2.2.1 ⟨w.take i,w.drop (i+3),by simpa only [hc] using hw⟩).elim
  | escape =>
    exact (hB.1.2.2.2.2 ⟨w.take i,w.drop (i+3),by simpa only [hc] using hw⟩).elim

theorem bfl_oneescape_successor_parents (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (hB : BFLBoundedWord M w) (hcount : escapeCount w=1) (a : ℕ) (ha : 2≤a)
    (he : w[a-2]?=some .escape) :
    (a≤w.length → olderLadderPred? w (a+1)=some (a-1)) ∧
    (a+1≤w.length → olderLadderPred? w (a+2)=some a) := by
  have hi : a-2<w.length := by
    by_contra h
    simp [List.getElem?_eq_none (by omega : w.length≤a-2)] at he
  have hg : w[a-2]=.escape := by simpa [List.getElem?_eq_getElem hi] using he
  obtain ⟨h1,h2⟩ := bfl_oneescape_next M w hB hcount (a-2) hi hg
  have h1' (h : a≤w.length) : w[a-1]'(by omega)=.one := by
    have h₁ := h1 (by omega)
    have hi₁ : a-2+1=a-1 := by omega
    simpa only [hi₁] using h₁
  have h2' (h : a+1≤w.length) : w[a]'(by omega)=.one := by
    have h₂ := h2 (by omega)
    have hi₂ : a-2+2=a := by omega
    simpa only [hi₂] using h₂
  refine ⟨fun h => ?_,fun h => ?_⟩
  · rw [bfl_marked_step M hM w hB a (by omega) h,h1' h]
  · have H := bfl_marked_step M hM w hB (a+1) (by omega) h
    have hidx : a+1-1=a := by omega
    simp only [hidx,h2' h] at H
    exact H

/-- Once the first two forced steps exist, the old side of the escape
cut is never again an older parent. -/
theorem bfl_oneescape_after_second (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (hB : BFLBoundedWord M w) (hcount : escapeCount w=1) (a : ℕ) (ha : 2≤a)
    (he : w[a-2]?=some .escape) (v : ℕ) (hv : a+2≤v) (hw : v≤w.length+1)
    (x : ℕ) (hx : olderLadderPred? w v=some x) : a≤x := by
  induction v using Nat.strong_induction_on generalizing x with
  | ind v ih =>
    by_cases h₀ : v=a+2
    · subst v
      have H := (bfl_oneescape_successor_parents M hM w hB hcount a ha he).2 (by omega)
      rw [H,Option.some.injEq] at hx
      omega
    · let u := v-1
      have hu : u+1=v := by dsimp [u]; omega
      have hu' : u≤w.length := by omega
      have H := bfl_marked_step M hM w hB u (by omega) hu'
      rw [hu,hx] at H
      have hn : u-1<w.length := by omega
      cases hc : w[u-1] with
      | escape => simp [hc] at H
      | one => simp [hc] at H; omega
      | zero => exact ih u (by omega) (by omega) (by omega) x (by simpa [hc] using H.symm)

/-- The repaired double gap in the actual edge set of a one-escape word. -/
theorem bfl_oneescape_real_hinge (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (t : LadderState) (ht : ladderRun emptyLadder w=some t)
    (hB : BFLBoundedWord M w) (hcount : escapeCount w=1) (a d : ℕ) (ha : 2≤a)
    (he : w[a-2]?=some .escape) (hd : a+2<d) (hdt : d≤t.last)
    (huniq : ∀ v,a<v → v≤d → w[v-2]?≠some .escape)
    (C : Finset ℕ) (haC : a∉C) (hbC : a+1∈C) (hdC : d∈C)
    (hpre : ∀ j<a,j∈C) (hgap : ∀ j,a+1<j → j<d → j∉C) :
    let F := (Finset.Ico a (a+1))∪(Finset.Ico (a+1+1) d)
    F.Nonempty ∧ Disjoint C F ∧
      ((F.card≤M-1 ∧ (selectedInside C t.edges).card+2*F.card+1≤
        (selectedInside (C∪F) t.edges).card) ∨
       (selectedInside C t.edges).card+2*F.card+2≤
        (selectedInside (C∪F) t.edges).card) := by
  let par : ℕ → ℕ := fun v => (olderLadderPred? w v).getD 0
  have hpos (v : ℕ) (hv : a<v) (hv' : v≤d) : olderLadderPred? w v=some (par v) := by
    have G := bfl_marked_incoming M hM w t ht hB v (by omega) (by omega)
    cases hp : olderLadderPred? w v with
    | none => exact (huniq v hv hv' (G.2.1.mp hp)).elim
    | some x => simp [par,hp]
  have G (v : ℕ) (hv : a<v) (hv' : v≤d) := bfl_marked_incoming M hM w t ht hB v (by omega) (by omega)
  have hspan (v : ℕ) (hv : a<v) (hv' : v≤d) :=
    (G v hv hv').2.2 _ (hpos v hv hv')
  have hl := (ladder_count_exponents t w ht).1
  have hlow : a≤par d := bfl_oneescape_after_second M hM w hB hcount a ha he d
    (by omega) (by omega) _ (hpos d (by omega) le_rfl)
  refine bfl_escape_hinge_repair M a (a+1) d t.edges C par ha rfl hd haC hbC hdC hpre hgap
    ⟨hlow,(hspan d (by omega) le_rfl).1⟩ ?_ ?_ ?_ ?_
  · intro hp
    have H := (hspan d (by omega) le_rfl).2
    rw [hp] at H
    simpa only [show a+1-3=a-2 by omega,he,show 3≤a+1 by omega,true_and,
      ite_true] using H
  · intro v hv hv'
    exact (bfl_marked_incoming M hM w t ht hB v (by omega) (by omega)).1 _ |>.mpr (Or.inl rfl)
  · intro v hv hv'
    exact (G v hv hv').1 _ |>.mpr (Or.inr (hpos v hv hv'))
  · exact fun v hv hv' => (hspan v hv hv').1

theorem oneescape_unique_index (w : List LadderLetter) (hcount : escapeCount w=1)
    (i j : ℕ) (hi : w[i]?=some .escape) (hj : w[j]?=some .escape) : i=j := by
  have nonempty (xs : List LadderLetter) (h : .escape∈xs) : 0<escapeCount xs := by
    unfold escapeCount
    apply List.length_pos_iff.mpr
    have hm : .escape∈xs.filter (·=.escape) := List.mem_filter.mpr ⟨h,by simp⟩
    intro hh
    simp [hh] at hm
  have contra (u v : ℕ) (huv : u<v) (hu : w[u]?=some .escape) (hv : w[v]?=some .escape) :
      False := by
    have L : LadderLetter.escape∈w.take v := List.mem_of_getElem? (i := u) (by
      rwa [List.getElem?_take,ite_eq_left huv])
    have R : LadderLetter.escape∈w.drop v := List.mem_of_getElem? (i := 0) (by
      simpa only [List.getElem?_drop,Nat.add_zero] using hv)
    have hsplit := escapeCount_append (w.take v) (w.drop v)
    rw [List.take_append_drop,hcount] at hsplit
    have l := nonempty _ L
    have r := nonempty _ R
    omega
  have H : ¬ i<j := fun h => contra i j h hi hj
  have H' : ¬ (j < i) := fun h => contra j i h hj hi
  omega

theorem bfl_oneescape_overjump_is_hinge (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (t : LadderState) (ht : ladderRun emptyLadder w=some t)
    (hB : BFLBoundedWord M w) (hcount : escapeCount w=1)
    (a e b x : ℕ) (ha : 2≤a) (hae : a≤e) (heb : e<b) (hb : b≤t.last)
    (he : w[e-2]?=some .escape) (hx : olderLadderPred? w b=some x) (hxa : x<a) :
    e=a ∧ b=a+1 ∧ x=a-1 := by
  have hE := (bfl_marked_incoming M hM w t ht hB b (by omega) hb).1 x |>.mpr (Or.inr hx)
  have hc := bfl_marked_cut w t ht e (by omega) he x b hE heb.le
  have hae' : e=a := by omega
  subst e
  have hl := (ladder_count_exponents t w ht).1
  have HH : b=a+1 := by
    by_contra hh
    have H := bfl_oneescape_after_second M hM w hB hcount a ha he b (by omega) (by omega) x hx
    omega
  exact ⟨rfl,HH,by omega⟩

theorem bfl_oneescape_hinge_not_terminal (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (t : LadderState) (ht : ladderRun emptyLadder w=some t)
    (hB : BFLBoundedWord M w) (a b y : ℕ) (ha : 2≤a) (hb : b=a+1)
    (hbt : b≤t.last) (hx : olderLadderPred? w b=some (a-1))
    (C : Finset ℕ) (haC : a∉C) (hyC : y∈C)
    (hyE : (y,t.last)∈t.edges) (hy : y≠a-1) : b<t.last := by
  by_contra hh
  have heq : b=t.last := by omega
  have H := (bfl_marked_incoming M hM w t ht hB b (by omega) hbt).1 y
    |>.mp (heq.symm ▸ hyE)
  rw [hx] at H
  rcases H with H|H
  · exact haC ((show y=a by omega) ▸ hyC)
  · exact hy (Option.some.inj H).symm

/-- Even with two escape letters, if the next step is not itself an
escape then the next two available steps are forced to be one. -/
theorem bfl_escape_next_nondefect (M : ℕ) (w : List LadderLetter) (hB : BFLBoundedWord M w)
    (i : ℕ) (hi : i<w.length) (he : w[i]=.escape)
    (h : i+1<w.length) (hne : w[i+1]≠.escape) :
    w[i+1]=.one ∧ (∀ h' : i+2<w.length,w[i+2]=.one) := by
  have h1 : w[i+1]=.one := by
    have hs := take_two_split w i hi h
    rw [he] at hs
    have hw : w=w.take i++[.escape,w[i+1]]++w.drop (i+2) := by
      rw [←hs,List.take_append_drop]
    cases hh : w[i+1] with
    | one => rfl
    | escape => exact (hne hh).elim
    | zero =>
      exact (hB.1.2.2.1 ⟨w.take i,w.drop (i+2),by simpa only [hh] using hw⟩).elim
  refine ⟨h1,?_⟩
  intro h'
  have hs := take_three_split w i hi h h'
  rw [he,h1] at hs
  have hw : w=w.take i++[.escape,.one,w[i+2]]++w.drop (i+3) := by
    rw [←hs,List.take_append_drop]
  cases hh : w[i+2] with
  | one => rfl
  | zero =>
    exact (hB.1.2.2.2.1 ⟨w.take i,w.drop (i+3),by simpa only [hh] using hw⟩).elim
  | escape =>
    exact (hB.1.2.2.2.2 ⟨w.take i,w.drop (i+3),by simpa only [hh] using hw⟩).elim

end JSP960.RemovalTerminalLaw
