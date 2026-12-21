module

public import RemovalTerminalLawEarlyTrackingBFLOuterGap
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants

def bflOuterRoots (z y : ℕ) : Finset ℕ := {0,1,y,z}

def bflOuterFree (z y : ℕ) : Finset ℕ := (Finset.Ico 2 z).erase y

def bflOuterEdges (s : LadderState) (y : ℕ) : Finset Edge :=
  s.edges.filter (fun e => e.1∈bflOuterFree s.last y ∨ e.2∈bflOuterFree s.last y)

theorem bflOuter_label_dichotomy (z y x : ℕ) (hx : x≤z) :
    x∈bflOuterRoots z y ∨ x∈bflOuterFree z y := by
  by_cases hh : x=0∨x=1∨x=y∨x=z
  · left
    simpa [bflOuterRoots] using hh
  · right
    simp only [bflOuterFree,Finset.mem_erase,Finset.mem_Ico]
    omega

theorem bflOuter_roots_free_disjoint (z y : ℕ) :
    Disjoint (bflOuterRoots z y) (bflOuterFree z y) := by
  rw [Finset.disjoint_left]
  intro x hx hh
  simp only [bflOuterRoots,Finset.mem_insert,Finset.mem_singleton] at hx
  simp only [bflOuterFree,Finset.mem_erase,Finset.mem_Ico] at hh
  omega

theorem bfl_noescape_outer_testEdges_count (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (s : LadderState) (h : ladderRun emptyLadder w=some s)
    (hB : BFLBoundedWord M w) (hno : .escape∉w) (hLen : w.length=3*M-1)
    (y : ℕ) (hy : y=s.last-1 ∨ y=olderLadderPred w s.last) :
    (bflOuterFree s.last y).card=3*M-3 ∧
    (bflOuterEdges s y).card=2*(3*M-3)+3 := by
  let z := s.last
  change y=z-1 ∨ y=olderLadderPred w z at hy
  have hz : z=3*M := by
    have hh := (ladder_count_exponents s w h).1
    omega
  have h0 : LadderGood emptyLadder := by simp [LadderGood,emptyLadder]
  have hs := (ladderRun_good_count _ _ _ h0 h).1
  have hIn (v : ℕ) (hv : 2≤v) (hv' : v≤z) :
      olderLadderPred w v+2≤v ∧ v≤olderLadderPred w v+M := by
    obtain ⟨_,_,_,_,hlo,hhi⟩ := bfl_noescape_prefix_pred M hM w hB hno v hv (by omega)
    exact ⟨hlo,hhi⟩
  have hylo : 2*M≤y := by
    have hh := (hIn z (by omega) le_rfl).2
    rcases hy with hy|hy <;> omega
  have hyhi : y<z := by
    have hh := (hIn z (by omega) le_rfl).1
    rcases hy with hy|hy <;> omega
  have hyedge : (y,z)∈s.edges :=
    (bfl_noescape_real_incoming M hM w s h hB hno z (by omega) le_rfl y).mpr hy
  have hU : (bflOuterFree z y).card=3*M-3 := by
    have hh : y∈Finset.Ico 2 z := Finset.mem_Ico.mpr ⟨by omega,hyhi⟩
    rw [bflOuterFree,Finset.card_erase_of_mem hh,Nat.card_Ico,hz]
    omega
  have hE : bflOuterEdges s y=s.edges.erase (y,z) := by
    ext e
    constructor
    · intro he
      obtain ⟨he,hf⟩ := Finset.mem_filter.mp he
      refine Finset.mem_erase.mpr ⟨?_,he⟩
      intro hh
      change e.1∈bflOuterFree z y ∨ e.2∈bflOuterFree z y at hf
      rw [hh] at hf
      simp [bflOuterFree] at hf
    · intro he
      obtain ⟨hne,he⟩ := Finset.mem_erase.mp he
      refine Finset.mem_filter.mpr ⟨he,?_⟩
      have hlt := (hs.2.1 e he).1
      have hle := (hs.2.1 e he).2
      have hlow : 2≤e.2 := by
        by_contra hh
        have H := ladderRun_only_new_larger_endpoint emptyLadder s w h0 h e he (by
          change e.2≤1
          exact Nat.le_of_lt_succ (lt_of_not_ge hh))
        simp [emptyLadder] at H
      by_cases hb : e.2∈bflOuterFree z y
      · exact Or.inr hb
      have hlast : e.2=y∨e.2=z := by
        simp only [bflOuterFree,Finset.mem_erase,Finset.mem_Ico] at hb
        omega
      have hf : e.1=e.2-1 ∨ e.1=olderLadderPred w e.2 :=
        (bfl_noescape_real_incoming M hM w s h hB hno e.2 hlow hle e.1).mp (by exact he)
      have hx : 2≤e.1 := by
        have hh := (hIn e.2 hlow hle).2
        rcases hf with h|h <;> rcases hlast with hy'|hz' <;> omega
      have hne' : e.1≠y := by
        intro hhy
        rcases hlast with h|h
        · omega
        · exact hne (Prod.ext hhy h)
      exact Or.inl (Finset.mem_erase.mpr ⟨hne',Finset.mem_Ico.mpr ⟨hx,by omega⟩⟩)
  have hplain : s.edges.card=2*w.length := by
    have hh := (ladder_count_exponents s w h).2
    have he : w.filter (·=.escape)=[] := by
      rw [List.filter_eq_nil_iff]
      simp only [decide_eq_true_eq]
      intro x hx he
      exact hno (he ▸ hx)
    simpa [he] using hh
  exact ⟨hU,by rw [hE,Finset.card_erase_of_mem hyedge,hplain,hLen]; omega⟩

/-- BFL Lemma 4.9 at the no-escape outer boundary, for any admissible
word of the maximal length and either predecessor as the fourth root.
Unlike the adjacent-root zigzag special case, arbitrary bounded fans
are included. The actual tested edge graph, not its approximation, is
balanced. -/
theorem bfl_noescape_outer_backward_balanced (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (s : LadderState) (h : ladderRun emptyLadder w=some s)
    (hB : BFLBoundedWord M w) (hno : .escape∉w) (hLen : w.length=3*M-1)
    (y : ℕ) (hy : y=s.last-1 ∨ y=olderLadderPred w s.last) :
    let U := bflOuterFree s.last y;
    let E := bflOuterEdges s y;
    ∀ C⊆U, U.card*(selectedInside (bflOuterRoots s.last y ∪ C) E).card≤E.card*C.card := by
  let z := s.last
  let U := bflOuterFree z y
  let R := bflOuterRoots z y
  let E := bflOuterEdges s y
  let K (C : Finset ℕ) := R∪C
  let cnt (C : Finset ℕ) := (selectedInside (K C) E).card
  have hz : z=3*M := by have hh := (ladder_count_exponents s w h).1; omega
  have h0g : LadderGood emptyLadder := by simp [LadderGood,emptyLadder]
  have hsg := (ladderRun_good_count _ _ _ h0g h).1
  obtain ⟨hU,hE⟩ := bfl_noescape_outer_testEdges_count M hM w s h hB hno hLen y hy
  change U.card=3*M-3 at hU
  change E.card=2*(3*M-3)+3 at hE
  have hroot : ∀ x≤z,x∈K U := by
    intro x hx
    exact Finset.mem_union.mpr (bflOuter_label_dichotomy z y x hx)
  have hcnt : cnt U=E.card := by
    unfold cnt selectedInside
    congr 1
    apply Finset.filter_eq_self.mpr
    intro e he
    have hh := hsg.2.1 e (Finset.mem_filter.mp he).1
    exact ⟨hroot _ (hh.1.le.trans hh.2),hroot _ hh.2⟩
  change ∀ C⊆U,U.card*cnt C≤E.card*C.card
  rw [←hcnt]
  apply rooted_balance_of_batch_additions U cnt
  intro C hCU hneq
  have hm : (U.filter fun v => v∉C).Nonempty := by
    by_contra hn
    have hC : U⊆C := by
      intro v hv
      by_contra hv'
      exact hn ⟨v,Finset.mem_filter.mpr ⟨hv,hv'⟩⟩
    exact hneq (Finset.Subset.antisymm hCU hC)
  obtain ⟨a,ha⟩ := hm
  obtain ⟨haU,hac⟩ := Finset.mem_filter.mp ha
  have hau := Finset.mem_Ico.mp (Finset.mem_erase.mp haU).2
  have haK : a∉K C := by
    intro ha'
    rcases Finset.mem_union.mp ha' with har|hac'
    · exact Finset.disjoint_left.mp (bflOuter_roots_free_disjoint z y) har haU
    · exact hac hac'
  have hlabel (v : ℕ) (hle : v≤z) (hv : v∉K C) : v∈U := by
    rcases bflOuter_label_dichotomy z y v hle with hr|hu
    · exact (hv (Finset.mem_union_left _ hr)).elim
    · exact hu
  have hp (v : ℕ) (hlo : 2≤v) (hhi : v≤z) :
      olderLadderPred w v+2≤v ∧ v≤olderLadderPred w v+M := by
    obtain ⟨_,_,_,_,h₁,h₂⟩ := bfl_noescape_prefix_pred M hM w hB hno v hlo (by omega)
    exact ⟨h₁,h₂⟩
  have hnext (v : ℕ) (hlo : 2≤v) (hhi : v<z) :
      olderLadderPred w (v+1)=olderLadderPred w v ∨ olderLadderPred w (v+1)=v-1 :=
    bfl_noescape_pred_consecutive M hM w hB hno v hlo (by omega)
  have hchain (v : ℕ) (hlo : 2≤v) (hhi : v≤z) (hK : v∉K C ∨ v-1∉K C) :
      (v-1,v)∈E := by
    refine Finset.mem_filter.mpr ⟨(bfl_noescape_real_incoming M hM w s h hB hno v hlo hhi (v-1)).mpr
      (Or.inl rfl),?_⟩
    rcases hK with hv|hv
    · exact Or.inr (hlabel _ hhi hv)
    · exact Or.inl (hlabel _ (by omega) hv)
  have hold (v : ℕ) (hlo : 2≤v) (hhi : v≤z) (hK : v∉K C ∨ olderLadderPred w v∉K C) :
      (olderLadderPred w v,v)∈E := by
    refine Finset.mem_filter.mpr ⟨(bfl_noescape_real_incoming M hM w s h hB hno v hlo hhi _).mpr
      (Or.inr rfl),?_⟩
    rcases hK with hv|hv
    · exact Or.inr (hlabel _ hhi hv)
    · have hl := (hp v hlo hhi).1
      exact Or.inl (hlabel _ (by omega) hv)
  have hrootmem (v : ℕ) (hv : v∈R) : v∈K C := Finset.mem_union_left _ hv
  have hterm : z-1∈K C ∨ olderLadderPred w z∈K C := by
    rcases hy with hy|hy
    · rw [←hy]; exact Or.inl (hrootmem y (by simp [R,bflOuterRoots]))
    · rw [←hy]; exact Or.inr (hrootmem y (by simp [R,bflOuterRoots]))
  obtain ⟨F,hFne,hFdis,hFsmall,hgain⟩ := noescape_outer_find_batch M z E (K C) _
    (hrootmem z (by simp [R,bflOuterRoots]))
    (hrootmem 0 (by simp [R,bflOuterRoots]))
    (hrootmem 1 (by simp [R,bflOuterRoots])) hterm hp hnext hchain hold
    ⟨a,hau.1,hau.2,haK⟩
  have hFU : F⊆U := by
    intro v hv
    exact hlabel _ (hFsmall v hv).2.le (fun hh => Finset.disjoint_left.mp hFdis hh hv)
  have hCF : Disjoint C F := Finset.disjoint_left.mpr
    (fun v hc => Finset.disjoint_left.mp hFdis (Finset.mem_union_right _ hc))
  let D := C∪F
  have hD : D⊆U := Finset.union_subset hCU hFU
  have hrc : D.card=C.card+F.card := Finset.card_union_of_disjoint hCF
  have hFpos := Finset.card_pos.mpr hFne
  have hh : K C∪F = K D := by dsimp [K,D]; rw [Finset.union_assoc]
  rw [hh] at hgain
  change (F.card≤M-1 ∧ cnt C+2*F.card+1≤cnt D) ∨ cnt C+2*F.card+3≤cnt D at hgain
  have hloss : (F.card≤M-1 ∧ 2*F.card+1≤cnt D-cnt C) ∨ 2*F.card+3≤cnt D-cnt C := by
    rcases hgain with ⟨h1,h2⟩|h2
    · exact Or.inl ⟨h1,by omega⟩
    · exact Or.inr (by omega)
  have hFbound : F.card≤3*M-3 := by rw [←hU]; exact Finset.card_le_card hFU
  have hnum := bfl_noescape_batch_arithmetic M F.card (cnt D-cnt C) hM hFbound hloss
  rw [←hE,←hU] at hnum
  have hmD : cnt C≤cnt D := by
    rcases hgain with ⟨_,hr⟩|hr <;> omega
  have hcD : cnt D=(cnt D-cnt C)+cnt C := by omega
  refine ⟨D,Finset.subset_union_left,hD,by omega,?_⟩
  rw [hcnt,hrc, Nat.mul_add, hcD, Nat.mul_add]
  omega

end JSP960.RemovalTerminalLaw
