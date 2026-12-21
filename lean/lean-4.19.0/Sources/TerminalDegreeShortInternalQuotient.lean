module

public import TerminalDegreeInternalDefectQuotient
@[expose] public section

/-! Short internal-first-extra charts have one frozen root. A smallest
free retained role can receive at most one ordinary edge; its lost
incidence pays the genuine extra even when both endpoints are exposed. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalTerminalLaw
noncomputable section

theorem degree_short_internal_extra_quotient {k : ℕ} (u : Fin k)
    (hu : ∀ v : Fin k,u≤v) (E : Finset (Fin k×Fin k))
    (hOrd : ∀ e∈E,e.1<e.2) (hRow : ∀ v,#({e∈E | e.2=v})≤2)
    (a : Fin k×Fin k) (hA : a.1≠a.2)
    (F : Finset (Fin k)) :
    (exposedTestEdges (insert a E) ({u}:Finset (Fin k)) F).card≤2*F.card := by
  classical
  let R : Finset (Fin k) := {u}
  let X := exposedTestEdges E R F
  let d (v : Fin k) := #({e∈X | e.2=v})
  have hX (e) (he : e∈X) : e∈E ∧ e.1∈R∪F ∧ e.2∈R∪F := mem_filter.mp he
  have hFree (e) (he : e∈X) : e.2∈F := by
    rcases mem_union.mp (hX e he).2.2 with hu'|hf
    · have hEq : e.2=u := mem_singleton.mp hu'
      exact ((not_lt_of_ge (hu e.1)) (hEq ▸ hOrd e (hX e he).1)).elim
    · exact hf
  have hCount : X.card=∑ v∈F,d v := card_eq_sum_card_fiberwise hFree
  have hD (v : Fin k) : d v≤2 :=
    (card_le_card (by intro e he; exact mem_filter.mpr ⟨(hX e (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩)).trans (hRow v)
  change (exposedTestEdges (insert a E) R F).card≤_
  by_cases hFn : F.Nonempty
  · let z := F.min' hFn
    have hz : z∈F := min'_mem _ _
    have hZ : d z≤1 := by
      have hS : {e∈X | e.2=z}⊆{(u,z)} := by
        intro e he
        obtain ⟨hE,hE2⟩:=mem_filter.mp he
        rcases mem_union.mp (hX e hE).2.1 with hh|hh
        · exact mem_singleton.mpr (Prod.ext (mem_singleton.mp hh) hE2)
        · have ht := hOrd e (hX e hE).1
          rw [hE2] at ht
          exact ((not_lt_of_ge (min'_le _ _ hh)) ht).elim
      simpa [d] using card_le_card hS
    have hSum : (∑ v∈F,d v)+1≤2*F.card := by
      have hS := sum_erase_add F d hz
      have hC := card_erase_add_one hz
      have hb : (∑ v∈F.erase z,d v)≤(F.erase z).card*2 := by
        calc
          _≤∑ _v∈F.erase z,2 := sum_le_sum (fun v _=>hD v)
          _=_ := by simp
      omega
    have hY : exposedTestEdges (insert a E) R F⊆insert a X := by
      rw [exposedTestEdges,filter_insert]
      split
      · exact Subset.refl _
      · exact subset_insert _ _
    have hs := (card_le_card hY).trans (card_insert_le a X)
    omega
  · have hE0 : F=∅ := not_nonempty_iff_eq_empty.mp hFn
    have hNo : exposedTestEdges (insert a E) R F=∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro e he
      obtain ⟨hB,h1,h2⟩:=mem_filter.mp he
      have hU1 : e.1=u := by simpa [R,hE0] using h1
      have hU2 : e.2=u := by simpa [R,hE0] using h2
      rcases mem_insert.mp hB with hq|hq
      · exact hA (by rw [←hq,hU1,hU2])
      · exact (lt_irrefl u) (by simpa [hU1,hU2] using hOrd e hq)
    simp [hNo]

#print axioms degree_short_internal_extra_quotient
end
end JSP960.TerminalDegreeAdaptive
