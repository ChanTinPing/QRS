module

public import RemovalTerminalLawEarlyTrackingBFLOneEscapeGain
public import RemovalTerminalLawEarlyTrackingBFLOuterBalance
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants

theorem bflOuter_selection_card (s : LadderState) (hsg : LadderGood s) (y : ℕ)
    (C : Finset ℕ) :
    (selectedInside (bflOuterRoots s.last y∪C) s.edges).card=
      (selectedInside (bflOuterRoots s.last y) s.edges).card+
      (selectedInside (bflOuterRoots s.last y∪C) (bflOuterEdges s y)).card := by
  classical
  let z := s.last
  let R := bflOuterRoots z y
  let E := bflOuterEdges s y
  change (selectedInside (R∪C) s.edges).card=
    (selectedInside R s.edges).card+(selectedInside (R∪C) E).card
  have hdis : Disjoint (selectedInside R s.edges) (selectedInside (R∪C) E) := by
    rw [Finset.disjoint_left]
    intro ed h₁ h₂
    have hR := (Finset.mem_filter.mp h₁).2
    have hE' := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2
    rcases hE' with he'|he'
    · exact Finset.disjoint_left.mp (bflOuter_roots_free_disjoint z y) hR.1 he'
    · exact Finset.disjoint_left.mp (bflOuter_roots_free_disjoint z y) hR.2 he'
  rw [←Finset.card_union_of_disjoint hdis]
  congr 1
  ext ed
  simp only [Finset.mem_union,selectedInside,Finset.mem_filter]
  constructor
  · intro ⟨he,ha,hb⟩
    have hle := hsg.2.1 ed he
    rcases bflOuter_label_dichotomy z y ed.1 (by omega) with ha'|ha'
    · rcases bflOuter_label_dichotomy z y ed.2 hle.2 with hb'|hb'
      · exact Or.inl ⟨he,ha',hb'⟩
      · exact Or.inr ⟨Finset.mem_filter.mpr ⟨he,Or.inr hb'⟩,ha,hb⟩
    · exact Or.inr ⟨Finset.mem_filter.mpr ⟨he,Or.inl ha'⟩,ha,hb⟩
  · rintro (⟨he,ha,hb⟩|⟨he,ha,hb⟩)
    · exact ⟨he,Or.inl ha,Or.inl hb⟩
    · exact ⟨(Finset.mem_filter.mp he).1,ha,hb⟩

theorem bfl_oneescape_outer_balance_from_batches (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (s : LadderState) (h : ladderRun emptyLadder w=some s)
    (hc : escapeCount w=1) (hLen : w.length=2*M)
    (y : ℕ) (hylo : 2≤y) (hyhi : y<s.last) (hyE : (y,s.last)∈s.edges)
    (batch : ∀ K : Finset ℕ, 0∈K → 1∈K → y∈K → s.last∈K →
      (∃ a, 2≤a ∧ a<s.last ∧ a∉K) →
      ∃ F : Finset ℕ, F.Nonempty ∧ Disjoint K F ∧ (∀ v∈F,2≤v ∧ v<s.last) ∧
      ((F.card≤M-1 ∧ (selectedInside K s.edges).card+2*F.card+1≤(selectedInside (K∪F) s.edges).card) ∨
       (selectedInside K s.edges).card+2*F.card+2≤(selectedInside (K∪F) s.edges).card)) :
    let U := bflOuterFree s.last y;
    let E := bflOuterEdges s y;
    ∀ C⊆U, U.card*(selectedInside (bflOuterRoots s.last y ∪ C) E).card≤E.card*C.card := by
  let z := s.last
  let U := bflOuterFree z y
  let R := bflOuterRoots z y
  let E := bflOuterEdges s y
  let K (C : Finset ℕ) := R∪C
  let cnt (C : Finset ℕ) := (selectedInside (K C) E).card
  have hz : z=2*M+1 := by have hh := (ladder_count_exponents s w h).1; omega
  have h0g : LadderGood emptyLadder := by simp [LadderGood,emptyLadder]
  have hsg := (ladderRun_good_count _ _ _ h0g h).1
  have hU : U.card=2*M-2 := by
    have hyI : y∈Finset.Ico 2 z := Finset.mem_Ico.mpr ⟨hylo,hyhi⟩
    rw [show U=(Finset.Ico 2 z).erase y by rfl,Finset.card_erase_of_mem hyI,Nat.card_Ico,hz]
    omega
  have hE : E.card≤2*(2*M-2)+2 := by
    have hsub : E⊆s.edges.erase (y,z) := by
      intro ed hed
      obtain ⟨he,hf⟩ := Finset.mem_filter.mp hed
      refine Finset.mem_erase.mpr ⟨?_,he⟩
      intro hh
      change ed.1∈bflOuterFree z y ∨ ed.2∈bflOuterFree z y at hf
      rw [hh] at hf
      simp [bflOuterFree] at hf
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hyE] at hcard
    have hh := (ladder_count_exponents s w h).2
    change s.edges.card+escapeCount w=2*w.length at hh
    omega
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
  have hrootmem (v : ℕ) (hv : v∈R) : v∈K C := Finset.mem_union_left _ hv
  obtain ⟨F,hFne,hFdis,hFsmall,hgain⟩ := batch (K C)
    (hrootmem 0 (by simp [R,bflOuterRoots]))
    (hrootmem 1 (by simp [R,bflOuterRoots]))
    (hrootmem y (by simp [R,bflOuterRoots]))
    (hrootmem z (by simp [R,bflOuterRoots])) ⟨a,hau.1,hau.2,haK⟩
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
  have hsC : (selectedInside (K C) s.edges).card=(selectedInside R s.edges).card+cnt C :=
    bflOuter_selection_card s hsg y C
  have hsD : (selectedInside (K D) s.edges).card=(selectedInside R s.edges).card+cnt D :=
    bflOuter_selection_card s hsg y D
  rw [hh,hsC,hsD] at hgain
  have hloss : (F.card≤M-1 ∧ 2*F.card+1≤cnt D-cnt C) ∨ 2*F.card+2≤cnt D-cnt C := by
    rcases hgain with ⟨h1,h2⟩|h2
    · exact Or.inl ⟨h1,by omega⟩
    · exact Or.inr (by omega)
  have hFbound : F.card≤2*M-2 := by rw [←hU]; exact Finset.card_le_card hFU
  have hnum : E.card*F.card≤U.card*(cnt D-cnt C) := by
    rw [hU]
    exact (Nat.mul_le_mul_right _ hE).trans (bfl_oneescape_batch_arithmetic M F.card _ hM hFbound hloss)
  have hmD : cnt C≤cnt D := by
    rcases hgain with ⟨_,hr⟩|hr <;> omega
  have hcD : cnt D=(cnt D-cnt C)+cnt C := by omega
  refine ⟨D,Finset.subset_union_left,hD,by omega,?_⟩
  rw [hcnt,hrc, Nat.mul_add, hcD, Nat.mul_add]
  omega

end JSP960.RemovalTerminalLaw
