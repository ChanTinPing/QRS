module

public import RemovalTerminalLawEarlyTrackingBFLSignedTriangle
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants

theorem bflOuter_all_escapes_before_root (w : List LadderLetter) (s : LadderState)
    (ht : ladderRun emptyLadder w=some s) (y : ℕ) (hy : (y,s.last)∈s.edges)
    (hye : w[y-1]?≠some .escape) (e : ℕ) (he : e∈bflDefectRows w) : e≤y := by
  obtain ⟨he₀,he'⟩ := (bflDefectRows_mem w e).mp he
  have hz := (ladder_count_exponents s w ht).1
  obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp he'
  have H := bfl_marked_cut w s ht e he₀ he' y s.last hy (by omega)
  have H' : e≠y+1 := by
    intro hh
    exact hye (by simpa only [hh,show y+1-2=y-1 by omega] using he')
  omega

/-- The fixed vertices of a real outer boundary test have exactly one
edge between them: the terminal distinguished edge yz. The argument
uses actual escape cut vertices, including consecutive escapes. -/
theorem bflOuter_exact_root_edge (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (s : LadderState) (ht : ladderRun emptyLadder w=some s) (hB : BFLBoundedWord M w)
    (hmax : bflOuterMaximal M w) (y : ℕ) (hy : (y,s.last)∈s.edges)
    (hye : w[y-1]?≠some .escape) :
    selectedInside (bflOuterRoots s.last y) s.edges={(y,s.last)} := by
  classical
  let z := s.last
  have hz := (ladder_count_exponents s w ht).1
  have h0 : LadderGood emptyLadder := by simp [LadderGood,emptyLadder]
  have hs := (ladderRun_good_count _ _ _ h0 ht).1
  have hw : M+1≤w.length := by rcases hmax with h|h|h <;> omega
  have hIn := bfl_marked_incoming M hM w s ht hB z (by omega) le_rfl
  have hy' : y<z ∧ z≤y+M := by
    rcases hIn.1 y |>.mp hy with H|H
    · omega
    · obtain ⟨hh,H'⟩ := hIn.2.2 y H
      split at H' <;> omega
  have hy₀ : 2≤y := by omega
  have hnoedges (x v : ℕ) (hx : x≤1) (hv : v=y∨v=z) : (x,v)∉s.edges := by
    intro hEdge
    have hv₀ : 2≤v := by rcases hv with H|H <;> omega
    have hvz : v≤z := by rcases hv with H|H <;> omega
    have hin := (bfl_marked_incoming M hM w s ht hB v hv₀ hvz).1 x |>.mp hEdge
    rcases hmax with ⟨hc,hlen⟩|⟨hc,hlen⟩|⟨hc,hlen⟩
    · have hbig : M+2≤v := by rcases hv with H|H <;> omega
      rcases hin with H|H
      · omega
      · have H' := (bfl_marked_incoming M hM w s ht hB v hv₀ hvz).2.2 x H
        have HH := H'.2
        split at HH <;> omega
    · have hne : (bflDefectRows w).Nonempty := Finset.card_pos.mp (by rw [bflDefectRows_card,hc]; decide)
      obtain ⟨e,he⟩ := hne
      have hEy := bflOuter_all_escapes_before_root w s ht y hy hye e he
      obtain ⟨he₀,he'⟩ := (bflDefectRows_mem w e).mp he
      have heV : e≤v := by rcases hv with H|H <;> omega
      have H := bfl_marked_cut w s ht e he₀ he' x v hEdge heV
      have He : e=2 := by omega
      subst e
      rcases hin with H|H
      · rcases hv with hv|hv <;> omega
      · have H' := bfl_oneescape_after_second M hM w hB hc 2 le_rfl he' v
          (by rcases hv with hv|hv <;> omega) (by omega) x H
        omega
    · have hn : ∃ e∈bflDefectRows w,e≠2 := by
        apply Classical.byContradiction
        intro H
        push Not at H
        have hsub : bflDefectRows w⊆({2} : Finset ℕ) := by
          intro e he
          exact Finset.mem_singleton.mpr (H e he)
        have hh := Finset.card_le_card hsub
        rw [bflDefectRows_card,hc,Finset.card_singleton] at hh
        omega
      obtain ⟨e,he,heN⟩ := hn
      have hEy := bflOuter_all_escapes_before_root w s ht y hy hye e he
      obtain ⟨he₀,he'⟩ := (bflDefectRows_mem w e).mp he
      have heV : e≤v := by rcases hv with H|H <;> omega
      have H := bfl_marked_cut w s ht e he₀ he' x v hEdge heV
      omega
  ext ed
  constructor
  · intro hed
    obtain ⟨hE,h₁,h₂⟩ := Finset.mem_filter.mp hed
    have HH := hs.2.1 ed hE
    have hlow : 2≤ed.2 := by
      by_contra hh
      have H := ladderRun_only_new_larger_endpoint emptyLadder s w h0 ht ed hE (by
        change ed.2≤1
        omega)
      simp [emptyLadder] at H
    simp only [bflOuterRoots,Finset.mem_insert,Finset.mem_singleton] at h₁ h₂
    have hv : ed.2=y∨ed.2=z := by
      rcases h₂ with h|h|h|h <;> omega
    have hx : ed.1=y := by
      rcases h₁ with H|H|H|H
      · exact (hnoedges ed.1 ed.2 (by omega) hv hE).elim
      · exact (hnoedges ed.1 ed.2 (by omega) hv hE).elim
      · exact H
      · omega
    have hz' : ed.2=z := by rcases hv with H|H <;> omega
    exact Finset.mem_singleton.mpr (Prod.ext hx hz')
  · intro he
    obtain rfl := Finset.mem_singleton.mp he
    exact Finset.mem_filter.mpr ⟨hy,by simp [bflOuterRoots],by simp [bflOuterRoots]⟩

theorem bflOuter_exact_erase_terminal (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (s : LadderState) (ht : ladderRun emptyLadder w=some s) (hB : BFLBoundedWord M w)
    (hmax : bflOuterMaximal M w) (y : ℕ) (hy : (y,s.last)∈s.edges)
    (hye : w[y-1]?≠some .escape) :
    bflOuterEdges s y=s.edges.erase (y,s.last) := by
  classical
  have h0 : LadderGood emptyLadder := by simp [LadderGood,emptyLadder]
  have hs := (ladderRun_good_count _ _ _ h0 ht).1
  have hR := bflOuter_exact_root_edge M hM w s ht hB hmax y hy hye
  ext e
  constructor
  · intro he
    obtain ⟨hE,hf⟩ := Finset.mem_filter.mp he
    refine Finset.mem_erase.mpr ⟨?_,hE⟩
    intro hh
    change e.1∈bflOuterFree s.last y ∨ e.2∈bflOuterFree s.last y at hf
    rw [hh] at hf
    simp [bflOuterFree] at hf
  · intro he
    obtain ⟨hne,hE⟩ := Finset.mem_erase.mp he
    have hh := hs.2.1 e hE
    refine Finset.mem_filter.mpr ⟨hE,?_⟩
    rcases bflOuter_label_dichotomy s.last y e.1 (hh.1.le.trans hh.2) with ha|ha
    · rcases bflOuter_label_dichotomy s.last y e.2 hh.2 with hb|hb
      · have H : e∈selectedInside (bflOuterRoots s.last y) s.edges := Finset.mem_filter.mpr ⟨hE,ha,hb⟩
        rw [hR] at H
        exact (hne (Finset.mem_singleton.mp H)).elim
      · exact Or.inr hb
    · exact Or.inl ha

end JSP960.RemovalTerminalLaw
