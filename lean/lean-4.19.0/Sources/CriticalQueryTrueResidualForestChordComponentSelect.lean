module

public import CriticalQueryTrueResidualForestChordComponentPartition
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

/-- Every actual nonempty component gives precisely the number of
selected tests used in the defect calculation. -/
theorem forest_chord_component_select (U : Finset V) (F : Finset (V×V)) (key : V→V)
    (rank : V→ℕ) (c : (forestChordPieceGraph F key).ConnectedComponent)
    (hF : ∀ e∈F,e.1∈U ∧ e.2∈U ∧ e.1≠e.2)
    (hSwap : ∀ e∈F,e.swap∉F)
    (hne : (forestChordComponentPieces F key c).Nonempty) :
    let P := forestChordComponentPieces F key c
    let E := forestChordComponentEdges F key c
    ∃ a : V→Option V, ∃ lev : V→ℕ, ∃ late : V→Bool,
      (U.filter (fun j=>(a j).isSome)).card=
        forestChordMinimalTests P.card (decide (2≤E.card)) ∧
      ∀ j i,a j=some i →
        key j∈P ∧ key i∈P ∧ i∈U ∧ j∈U ∧ ((i,j)∈F ∨ (j,i)∈F) ∧
        (lev (key i)<lev (key j) ∨ (lev (key i)=lev (key j) ∧
          (rank i<rank j ∨ (rank i=rank j ∧ late i=false ∧ late j=true)))) := by
  classical
  dsimp only
  let P := forestChordComponentPieces F key c
  let E := forestChordComponentEdges F key c
  let W := U.filter (fun z=>key z∈P)
  have hGet (e : V×V) (he : e∈E) : e.1∈W ∧ e.2∈W ∧ e.1≠e.2 := by
    have hf := hF e (mem_filter.mp he).1
    have hP := forest_chord_component_edges_incident F key c e he
    exact ⟨mem_filter.mpr ⟨hf.1,hP.1⟩,mem_filter.mpr ⟨hf.2.1,hP.2⟩,hf.2.2⟩
  have hPpos := card_pos.mpr hne
  have hbfs := forest_chord_piece_component_spanning P W E key
    (fun e he=>⟨(hGet e he).1,(hGet e he).2.1⟩) (forest_chord_component_connected F key c hne)
  have hPass (a : V→Option V) (ha : ∀ j i,a j=some i → i∈W ∧ j∈W) :
      (U.filter (fun j=>(a j).isSome))=W.filter (fun j=>(a j).isSome) := by
    ext j
    constructor
    · intro hj
      obtain ⟨i,hi⟩:=Option.isSome_iff_exists.mp (mem_filter.mp hj).2
      exact mem_filter.mpr ⟨(ha j i hi).2,(mem_filter.mp hj).2⟩
    · intro hj
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hj).1).1,(mem_filter.mp hj).2⟩
  by_cases hOne : P.card≤1
  · obtain ⟨r,hr⟩:=hne
    obtain ⟨e,he⟩:=forest_chord_component_has_edge F key c ⟨r,hr⟩
    obtain ⟨he1,he2,heNe⟩:=hGet e he
    have hP1 (v : V) (hv : v∈P) : v=r := card_le_one.mp hOne v hv r hr
    obtain ⟨a,late,hCard,hA⟩:=forest_chord_one_internal W E key rank e he ⟨he1,he2⟩ heNe r
      ⟨hP1 _ (mem_filter.mp he1).2,hP1 _ (mem_filter.mp he2).2⟩
    refine ⟨a,fun _=>0,late,?_,?_⟩
    · rw [hPass a (fun j i h=>⟨(hA j i h).1,(hA j i h).2.1⟩),hCard]
      simp [forestChordMinimalTests,hOne,P]
    · intro j i h
      obtain ⟨hi,hj,hE,_,_,hTie⟩:=hA j i h
      exact ⟨(mem_filter.mp hj).2,(mem_filter.mp hi).2,(mem_filter.mp hi).1,(mem_filter.mp hj).1,
        hE.imp (fun h=>(mem_filter.mp h).1) (fun h=>(mem_filter.mp h).1),Or.inr ⟨rfl,hTie⟩⟩
  · by_cases hTwo : P.card=2 ∧ 2≤E.card
    · obtain ⟨a₀,lev₀,hCard₀,hA₀⟩:=hbfs
      have hn : (W.filter (fun j=>(a₀ j).isSome)).Nonempty := card_pos.mp (by rw [hCard₀,hTwo.1]; decide)
      obtain ⟨j,hj⟩:=hn
      obtain ⟨i,hi⟩:=Option.isSome_iff_exists.mp (mem_filter.mp hj).2
      obtain ⟨hiW,hjW,hIC,hDepth⟩:=hA₀ j i hi
      let r := key i
      let s := key j
      have hr : r∈P := (mem_filter.mp hiW).2
      have hs : s∈P := (mem_filter.mp hjW).2
      change lev₀ r<lev₀ s at hDepth
      have hrs : r≠s := fun h=>Nat.lt_irrefl _ (h ▸ hDepth)
      have hP2 : P={r,s} := by
        symm
        apply eq_of_subset_of_card_le
        · intro v hv
          rcases mem_insert.mp hv with h|h
          · exact h.symm ▸ hr
          · exact (mem_singleton.mp h).symm ▸ hs
        · simp [hTwo.1,hrs]
      have hCross : ∃ d∈E,forestCrossingChord key r s d := by
        rcases hIC with h|h
        · exact ⟨(i,j),h,Or.inl ⟨rfl,rfl⟩⟩
        · exact ⟨(j,i),h,Or.inr ⟨rfl,rfl⟩⟩
      obtain ⟨d,hd,hD⟩:=hCross
      have hex : (E.erase d).Nonempty := card_pos.mp (by rw [card_erase_of_mem hd]; omega)
      obtain ⟨e,he'⟩:=hex
      obtain ⟨hNe,he⟩:=mem_erase.mp he'
      have hStatic (x : V) (hx : x∈W) : key x=r ∨ key x=s := by
        have h := (mem_filter.mp hx).2
        rw [hP2] at h
        simpa using h
      obtain ⟨d1,d2,_⟩:=hGet d hd
      obtain ⟨e1,e2,eNe⟩:=hGet e he
      have hCast (a : V→Option V) (lev : V→ℕ) (late : V→Bool)
          (hCard : (W.filter (fun j=>(a j).isSome)).card=2)
          (hTest : ∀ j i,a j=some i →
            i∈W ∧ j∈W ∧ ((i,j)∈E ∨ (j,i)∈E) ∧
            (lev (key i)<lev (key j) ∨ (lev (key i)=lev (key j) ∧
              (rank i<rank j ∨ (rank i=rank j ∧ late i=false ∧ late j=true))))) :
          ∃ aa : V→Option V, ∃ ll : V→ℕ,∃ tt : V→Bool,
            (U.filter (fun j=>(aa j).isSome)).card=
              forestChordMinimalTests P.card (decide (2≤E.card)) ∧
            ∀ j i,aa j=some i →
              key j∈P ∧ key i∈P ∧ i∈U ∧ j∈U ∧ ((i,j)∈F ∨ (j,i)∈F) ∧
              (ll (key i)<ll (key j) ∨ (ll (key i)=ll (key j) ∧
                (rank i<rank j ∨ (rank i=rank j ∧ tt i=false ∧ tt j=true)))) := by
        refine ⟨a,lev,late,?_,?_⟩
        · rw [hPass a (fun j i h=>⟨(hTest j i h).1,(hTest j i h).2.1⟩),hCard]
          simp [forestChordMinimalTests,hTwo.1,hTwo.2]
        · intro j i h
          obtain ⟨hi,hj,hE,ht⟩:=hTest j i h
          exact ⟨(mem_filter.mp hj).2,(mem_filter.mp hi).2,(mem_filter.mp hi).1,(mem_filter.mp hj).1,
            hE.imp (fun h=>(mem_filter.mp h).1) (fun h=>(mem_filter.mp h).1),ht⟩
      rcases hStatic _ e1 with he1|he1 <;> rcases hStatic _ e2 with he2|he2
      · obtain ⟨a,lev,late,hCard,hA⟩:=forest_chord_internal_then_cross W E key rank e d he hd
          ⟨e1,e2⟩ ⟨d1,d2⟩ eNe r s hrs ⟨he1,he2⟩ hD
        exact hCast a lev late hCard (fun j i h=>by
          obtain ⟨hi,hj,hE,_,_,ht⟩:=hA j i h
          exact ⟨hi,hj,hE,ht⟩)
      · obtain ⟨a,lev,hCard,hA⟩:=forest_chord_two_cross_schedule W E key r s hrs e d he hd
          ⟨e1,e2⟩ ⟨d1,d2⟩ (Or.inl ⟨he1,he2⟩) hD hNe
          (fun h=>hSwap d (mem_filter.mp hd).1 (h ▸ (mem_filter.mp he).1))
        exact hCast a lev (fun _=>false) hCard (fun j i h=>by
          obtain ⟨hi,hj,hE,_,_,ht⟩:=hA j i h
          exact ⟨hi,hj,hE,Or.inl ht⟩)
      · obtain ⟨a,lev,hCard,hA⟩:=forest_chord_two_cross_schedule W E key r s hrs e d he hd
          ⟨e1,e2⟩ ⟨d1,d2⟩ (Or.inr ⟨he1,he2⟩) hD hNe
          (fun h=>hSwap d (mem_filter.mp hd).1 (h ▸ (mem_filter.mp he).1))
        exact hCast a lev (fun _=>false) hCard (fun j i h=>by
          obtain ⟨hi,hj,hE,_,_,ht⟩:=hA j i h
          exact ⟨hi,hj,hE,Or.inl ht⟩)
      · obtain ⟨a,lev,late,hCard,hA⟩:=forest_chord_internal_then_cross W E key rank e d he hd
          ⟨e1,e2⟩ ⟨d1,d2⟩ eNe s r hrs.symm ⟨he1,he2⟩ hD.symm
        exact hCast a lev late hCard (fun j i h=>by
          obtain ⟨hi,hj,hE,_,_,ht⟩:=hA j i h
          exact ⟨hi,hj,hE,ht⟩)
    · obtain ⟨a,lev,hCard,hA⟩:=hbfs
      refine ⟨a,lev,fun _=>false,?_,?_⟩
      · rw [hPass a (fun j i h=>⟨(hA j i h).1,(hA j i h).2.1⟩),hCard]
        unfold forestChordMinimalTests
        change P.card-1=(if P.card≤1 then 1 else if P.card=2 then
          if decide (2≤E.card) then 2 else 1 else P.card-1)
        by_cases h₂ : P.card=2
        · have hN : ¬2≤E.card := fun h=>hTwo ⟨h₂,h⟩
          simp [h₂,hN]
        · simp [hOne,h₂]
      · intro j i h
        obtain ⟨hi,hj,hE,ht⟩:=hA j i h
        exact ⟨(mem_filter.mp hj).2,(mem_filter.mp hi).2,(mem_filter.mp hi).1,(mem_filter.mp hj).1,
          hE.imp (fun h=>(mem_filter.mp h).1) (fun h=>(mem_filter.mp h).1),Or.inl ht⟩
end
end JSP960.CriticalQuery.FixedSample
