module

public import TerminalDegreeLongActualWordCount
public import TerminalDegreeShortCutRoleCount
@[expose] public section

/-!
# Frozen physical marker maps
The long count takes the actual suffix focus boundary and the prescribed
label. The short count additionally keeps the seed edge positive while
leaving its neighbour free to range over the cutoff row.
-/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open JSP960.BookPrivateCavity.SameM JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def degreeFrozenMarkerMap {n L : ℕ} (U : Finset ℕ) (w : Fin n)
    (hU : ∀ x∈U,x<n) (i : Fin (U.card+L+1)) : Fin n :=
  if h : i.val<U.card then
    ⟨U.toList[i.val]'(by simpa using h),hU _ (mem_toList.mp
      (List.getElem_mem (l:=U.toList) (by simpa using h)))⟩
  else w

theorem degree_actual_long_marker_attachment
    (g : Graph) (U : Finset ℕ) (last : Option ℕ)
    (zs : List ℕ) (es : List Edge) (os : List Offer)
    (h : degreeParentChart g U last zs es os) (hFresh : degreeFreshAlong U zs)
    {L n : ℕ} (hm : zs.length=L+1) (hU : ∀ v∈U,v<n) (hZ : ∀ z∈zs,z<n)
    (w : Fin n) (hw : zs.getLast?=some w.val) :
    ∃ (P : DegreeRolePlan (U.card+L+1) (L+1)) (f : Fin (U.card+L+1)→Fin n),
      degreeLongLegalPlan U.card L P ∧
      f∈degreePositiveChartEmbeddings (degreeLongRootRoles U.card L) (degreeFrozenMarkerMap U w hU)
        (degreeRoleTestEdges P (degreeLongRootRoles U.card L)) g ∧
      os.map faceVerts=degreeRoleDecode P f := by
  classical
  have hUZ : ∀ z∈U.toList++zs,z<n := by
    intro z hz
    rcases List.mem_append.mp hz with hM|hM
    · exact hU z (mem_toList.mp hM)
    · exact hZ z hM
  apply degree_actual_long_chart_with_pins g U last zs es os h hFresh hm hUZ (degreeFrozenMarkerMap U w hU)
  intro i hi
  have hR := (mem_filter.mp hi).2
  rcases hR with hA|hA
  · rw [degreeFrozenMarkerMap,dite_eq_left hA]
    exact List.getElem_append_left (by simpa using hA)
  · have hi' : ¬i.val<U.card := by omega
    rw [degreeFrozenMarkerMap,dite_eq_right hi']
    have hL : U.toList.length+L=i.val := by simp [hA]
    have hZL : L<zs.length := by omega
    have hA' : (U.toList++zs)[i.val]'(by simp; omega)=zs[L] := by
      simpa only [Nat.add_comm L U.toList.length,hL] using (List.getElem_append_right' U.toList hZL).symm
    rw [hA']
    have hLast : zs.length-1=L := by omega
    simpa [List.getLast?_eq_getElem?,hLast,List.getElem?_eq_getElem hZL] using hw

#print axioms degree_actual_long_marker_attachment
end
end JSP960.TerminalDegreeAdaptive
