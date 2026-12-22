module

public import TrueFourCycleIndependentOffFreshActualAtlasSaturation
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- In the nonempty left arm the joined link path's internal
vertices are L ++ [v] ++ R, traversing the return arm backwards.
The chronological reduced raw read instead uses R.reverse.
Nodup and all excluded-trunk tests are identical. -/
theorem off_fresh_long_internal_reverse_right
    (Core L R : List ℕ) (v : ℕ) :
    (Core ++ (L++[v]) ++ R).Nodup ↔
      (Core ++ (L++[v]) ++ R.reverse).Nodup := by
  simp only [List.nodup_append',List.nodup_reverse,List.disjoint_left,List.mem_reverse]

/-- In the empty left arm the retained copy v is already in Core:
neither reversal nor the endpoint trim enrolls it a second time. -/
theorem off_fresh_empty_left_internal_reverse_right (Core R : List ℕ) :
    (Core++R).Nodup ↔ (Core++R.reverse).Nodup := by
  simp only [List.nodup_append',List.nodup_reverse,List.disjoint_left,List.mem_reverse]

theorem off_fresh_long_internal_fresh_reverse_right (Core L R : List ℕ) (v z : ℕ) :
    z∉Core++(L++[v])++R ↔ z∉Core++(L++[v])++R.reverse := by
  simp only [List.mem_append,List.mem_reverse]

/-- Read the original two outward sequences from the true link path
with prescribed ordered endpoints and split. The marked meeting
occurs once in the joined path and twice only in the two reads. -/
theorem off_fresh_long_actual_walk_prescribed_split
    (x y v : ℕ) (L R : List ℕ) :
    let Walk := offFreshJoin (x::L) (R++[y]) v
    Walk=x::(L++[v]++R)++[y] ∧
      Walk.take (L.length+2)=x::L++[v] ∧
      (Walk.drop (L.length+1)).reverse=y::(R.reverse++[v]) := by
  intro Walk
  have hDec := off_fresh_join_decode (x::L) (R++[y]) v
  refine ⟨?_,?_,?_⟩
  · simp [Walk,offFreshJoin,List.append_assoc]
  · simpa [Walk,Nat.add_assoc] using hDec.1
  · simpa [Walk,List.reverse_append,List.append_assoc] using hDec.2.1

#print axioms off_fresh_long_internal_reverse_right
#print axioms off_fresh_long_actual_walk_prescribed_split
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
