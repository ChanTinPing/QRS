module

public import TrueFourCycleIndependentOffShortSoleAliasPostTopDisjoint
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookJointSurvival JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

def offShortAliasRimPathEdges : List ℕ→Finset Edge
  | a::b::r => insert (edge a b) (offShortAliasRimPathEdges (b::r))
  | _ => ∅

theorem off_short_alias_rim_path_edge_vertices (L : List ℕ) (e : Edge)
    (h : e∈offShortAliasRimPathEdges L) : e.1∈L ∧ e.2∈L := by
  induction L with
  | nil => simp [offShortAliasRimPathEdges] at h
  | cons a L ih =>
    cases L with
    | nil => simp [offShortAliasRimPathEdges] at h
    | cons b L =>
      rcases Finset.mem_insert.mp h with rfl|h
      · rcases le_total a b with h|h
        · simp [edge, min_eq_left h,max_eq_right h]
        · simp [edge, min_eq_right h,max_eq_left h]
      · exact ⟨List.mem_cons_of_mem _ (ih h).1,List.mem_cons_of_mem _ (ih h).2⟩

theorem off_short_alias_nodup_path_card (L : List ℕ) (hL : L.Nodup) :
    (offShortAliasRimPathEdges L).card=L.length-1 := by
  induction L with
  | nil => simp [offShortAliasRimPathEdges]
  | cons a L ih =>
    cases L with
    | nil => simp [offShortAliasRimPathEdges]
    | cons b L =>
      obtain ⟨hNot,hTail⟩ := List.nodup_cons.mp hL
      have hNew : edge a b∉offShortAliasRimPathEdges (b::L) := by
        intro h
        have hV := off_short_alias_rim_path_edge_vertices (b::L) _ h
        rcases le_total a b with h|h
        · exact hNot (by simpa [edge,min_eq_left h] using hV.1)
        · exact hNot (by simpa [edge,max_eq_left h] using hV.2)
      rw [offShortAliasRimPathEdges,Finset.card_insert_of_not_mem hNew,ih hTail]
      simp

/-- Path list has no closing edge when there are at least three
distinct rim labels. The case of length 2 was excluded using actual
omission and shared-index equality, not by a wheel convention. -/
theorem off_short_alias_closing_not_path (a b : ℕ) (L : List ℕ)
    (hLen : 0<L.length) (hN : (a::L++[b]).Nodup) :
    edge a b∉offShortAliasRimPathEdges (a::L++[b]) := by
  cases L with
  | nil => simp at hLen
  | cons c L =>
    let R := c::L++[b]
    have hR : (a::R).Nodup := hN
    obtain ⟨ha,hR⟩ := List.nodup_cons.mp hR
    intro h
    change edge a b∈insert (edge a c) (offShortAliasRimPathEdges R) at h
    rcases Finset.mem_insert.mp h with h|h
    · rcases edge_eq_iff.mp h with h|h
      · have hc : c∉L++[b] := (List.nodup_cons.mp hR).1
        exact hc (by rw [←h.2]; simp)
      · exact ha (h.1 ▸ List.mem_cons_self)
    · have hV := off_short_alias_rim_path_edge_vertices R _ h
      rcases le_total a b with h|h
      · exact ha (by simpa [edge,min_eq_left h] using hV.1)
      · exact ha (by simpa [edge,max_eq_left h] using hV.2)

end
end JSP960.TrueFourCycle
