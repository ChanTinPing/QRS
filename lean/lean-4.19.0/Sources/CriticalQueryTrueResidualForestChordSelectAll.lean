module

public import CriticalQueryTrueResidualForestChordComponentSelect
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

/-- A simultaneous certificate for a completely arbitrary finite set
of canonical chord pairs. The exponent is the sum of the exact
component-selected test counts, including loops and double chords. -/
theorem forest_chord_select_all_components (U : Finset V) (F : Finset (V×V))
    (key : V→V) (rank : V→ℕ)
    (hF : ∀ e∈F,e.1∈U ∧ e.2∈U ∧ e.1≠e.2)
    (hSwap : ∀ e∈F,e.swap∉F) :
    let G := forestChordPieceGraph F key
    let S := (forestChordActiveRoots F key).image G.connectedComponentMk
    ∃ a : V→Option V, ∃ lev tie : V→ℕ,
      (U.filter (fun j=>(a j).isSome)).card=
        ∑ c∈S,forestChordMinimalTests (forestChordComponentPieces F key c).card
          (decide (2≤(forestChordComponentEdges F key c).card)) ∧
      (∀ j i,a j=some i → i∈U ∧ j∈U ∧ ((i,j)∈F ∨ (j,i)∈F) ∧
        (lev (key i)<lev (key j) ∨ (lev (key i)=lev (key j) ∧ tie i<tie j))) ∧
      ∀ i j,rank i<rank j → tie i<tie j := by
  classical
  dsimp only
  let G := forestChordPieceGraph F key
  let S := (forestChordActiveRoots F key).image G.connectedComponentMk
  let W := U.filter (fun v=>G.connectedComponentMk (key v)∈S)
  have hW : ∀ e∈F,e.1∈W ∧ e.2∈W ∧ e.1≠e.2 := by
    intro e he
    obtain ⟨h1,h2,hn⟩:=hF e he
    exact ⟨mem_filter.mpr ⟨h1,mem_image_of_mem _ (mem_union_left _ (mem_image_of_mem _ he))⟩,
      mem_filter.mpr ⟨h2,mem_image_of_mem _ (mem_union_right _ (mem_image_of_mem _ he))⟩,hn⟩
  have hne : ∀ c∈S,(forestChordComponentPieces F key c).Nonempty := by
    intro c hc
    obtain ⟨v,hv,he⟩:=mem_image.mp hc
    exact ⟨v,mem_filter.mpr ⟨hv,he⟩⟩
  have h := fun c (hc : c∈S)=>forest_chord_component_select W F key rank c hW hSwap (hne c hc)
  choose a lev late hCard hTest using h
  let a' := fun c=>if hc : c∈S then a c hc else fun _=>none
  let lev' := fun c=>if hc : c∈S then lev c hc else fun _=>0
  let late' := fun c=>if hc : c∈S then late c hc else fun _=>false
  have hLoc : ∀ c∈S,∀ j i,a' c j=some i →
      G.connectedComponentMk (key j)=c ∧ G.connectedComponentMk (key i)=c ∧ i∈W ∧ j∈W ∧
      ((i,j)∈F ∨ (j,i)∈F) ∧
      (lev' c (key i)<lev' c (key j) ∨
        (lev' c (key i)=lev' c (key j) ∧
          (rank i<rank j ∨ (rank i=rank j ∧ late' c i=false ∧ late' c j=true)))) := by
    intro c hc j i h
    unfold a' at h
    rw [dite_eq_left hc] at h
    obtain ⟨hj,hi,hiW,hjW,hF,hL⟩:=hTest c hc j i h
    exact ⟨(mem_filter.mp hj).2,(mem_filter.mp hi).2,hiW,hjW,hF,
      by simpa [lev',late',hc] using hL⟩
  obtain ⟨tag,le,ti,hCt,hOrd,hRank⟩:=forest_chord_glue_component_tags W S key
    G.connectedComponentMk rank F a' lev' late' (fun _ hv=>(mem_filter.mp hv).2) hLoc
  refine ⟨tag,le,ti,?_,?_,hRank⟩
  · have hSet : (U.filter (fun j=>(tag j).isSome))=W.filter (fun j=>(tag j).isSome) := by
      ext j
      constructor
      · intro h
        obtain ⟨i,he⟩:=Option.isSome_iff_exists.mp (mem_filter.mp h).2
        exact mem_filter.mpr ⟨(hOrd j i he).2.1,(mem_filter.mp h).2⟩
      · intro h
        exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
    rw [hSet,hCt]
    apply sum_congr rfl
    intro c hc
    simpa [a',hc] using hCard c hc
  · intro j i h
    obtain ⟨hi,hj,hF,hL⟩:=hOrd j i h
    exact ⟨(mem_filter.mp hi).1,(mem_filter.mp hj).1,hF,hL⟩
end
end JSP960.CriticalQuery.FixedSample
