module

public import TrueFourCycleIndependentOffShortSoleAliasActualRimHost
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookJointSurvival JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- Join through a single kept meeting endpoint. There is no bridge
edge not already present on one of the two paths. -/
theorem off_short_alias_rim_path_append_at_last
    (L V : List ℕ) (y : ℕ) (h : L.getLast?=some y) :
    offShortAliasRimPathEdges (L++V)=
      offShortAliasRimPathEdges L∪offShortAliasRimPathEdges (y::V) := by
  induction L with
  | nil => simp at h
  | cons x L ih =>
    cases L with
    | nil =>
      have hx : x=y := by simpa using h
      simp [offShortAliasRimPathEdges,hx]
    | cons z L =>
      have hL : (z::L).getLast?=some y := by simpa using h
      change insert (edge x z) (offShortAliasRimPathEdges ((z::L)++V))=
        insert (edge x z) (offShortAliasRimPathEdges (z::L))∪offShortAliasRimPathEdges (y::V)
      rw [ih hL,Finset.insert_union]

theorem off_short_alias_rim_path_reverse (L : List ℕ) :
    offShortAliasRimPathEdges L.reverse=offShortAliasRimPathEdges L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases L with
    | nil => rfl
    | cons b L =>
      have hLast : ((b::L).reverse).getLast?=some b := by simp
      rw [List.reverse_cons,off_short_alias_rim_path_append_at_last _ _ b hLast,ih]
      simp only [offShortAliasRimPathEdges]
      rw [edge_comm b a,Finset.union_comm,Finset.insert_union,Finset.empty_union]

theorem off_short_alias_joined_has_actual_edges
    (L R : List ℕ) (y : ℕ) (hL : L.getLast?=some y) (hR : R.getLast?=some y) :
    offShortAliasRimPathEdges (offShortAliasJoinedRim L R) =
      offShortAliasRimPathEdges L ∪ offShortAliasRimPathEdges R := by
  have hHead : R.reverse.head?=some y := by simpa using hR
  have hh : y::R.reverse.drop 1=R.reverse := by
    cases hRev : R.reverse with
    | nil => simp [hRev] at hHead
    | cons a A =>
      have ha : a=y := by simpa [hRev] using hHead
      simp [hRev,ha]
  unfold offShortAliasJoinedRim
  rw [off_short_alias_rim_path_append_at_last _ _ y hL,hh,off_short_alias_rim_path_reverse]

end
end JSP960.TrueFourCycle
