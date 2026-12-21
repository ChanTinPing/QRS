module

public import CriticalQueryOccClockSupport
public import CriticalQueryPrivateOccWalk
@[expose] public section

/-!
# Complete five-leg positive payment for each of the three mark topologies
This does not apply at a non-occurrence read reusing a physical random
clock. Here the actual sample is dominated by fresh indexed proposal
coordinates; a common ancestor stem receives exactly one payment.
-/
namespace JSP960.CriticalQuery.Reference.Occurrence
open Finset
variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
theorem separateHeads_append_left {a b c : List V} (hab : separateHeads a b)
    (ha : a≠[]) : separateHeads (a++c) b := by
  intro _ hb
  cases a with
  | nil => exact (ha rfl).elim
  | cons x xs => exact hab (by simp) hb

omit [DecidableEq V] in
theorem separateHeads_append_right {a b c : List V} (hab : separateHeads a b)
    (hb : b≠[]) : separateHeads a (b++c) := by
  intro ha _
  cases b with
  | nil => exact (hb rfl).elim
  | cons x xs => exact hab ha (by simp)

omit [DecidableEq V] in
theorem separateHeads_symm {a b : List V} (hab : separateHeads a b) : separateHeads b a :=
  fun hb ha e => hab ha hb e.symm

theorem fwd_union_common (D A B : Finset (List V)) :
    (D∪A)∪(D∪B) = D∪(A∪B) := by
  ext z
  simp only [mem_union]
  tauto

theorem all_disj_right {A B C : Finset (List V)}
    (hB : Disjoint A B) (hC : Disjoint A C) : Disjoint A (B∪C) := by
  apply disjoint_left.mpr
  intro w hA hBC
  rcases mem_union.mp hBC with hb | hc
  · exact disjoint_left.mp hB hA hb
  · exact disjoint_left.mp hC hA hc

theorem two_arms_share_stem (s t a b : List V) :
    forwardCoords s (t++a) ∪ forwardCoords s (t++b) =
      forwardCoords s t ∪
        (forwardCoords (s++t) a ∪ forwardCoords (s++t) b) := by
  rw [forwardCoords_append,forwardCoords_append,fwd_union_common]

theorem support_three_stem (s t u a b c : List V) (hab : separateHeads a b)
    (hcu : separateHeads c u)
    (hzero : u=[] → separateHeads c a ∧ separateHeads c b) :
    ((forwardCoords s (t++u++a)∪forwardCoords s (t++u++b))∪forwardCoords s (t++c)).card =
      t.length+u.length+a.length+b.length+c.length := by
  simp only [List.append_assoc]
  rw [two_arms_share_stem s t (u++a) (u++b),forwardCoords_append s t c,fwd_union_common]
  let S := forwardCoords s t
  let A := forwardCoords (s++t) (u++a)
  let B := forwardCoords (s++t) (u++b)
  let C := forwardCoords (s++t) c
  have hD : Disjoint S ((A∪B)∪C) := all_disj_right
    (all_disj_right (forwardCoords_append_disjoint s t (u++a)) (forwardCoords_append_disjoint s t (u++b)))
    (forwardCoords_append_disjoint s t c)
  have hs (d : List V) (hd : separateHeads c d) : Disjoint C (forwardCoords (s++t) d) :=
    forwardCoords_siblings _ _ _ hd
  have huz : Disjoint (A∪B) C := by
    apply Disjoint.symm
    apply all_disj_right
    · by_cases hn : u=[]
      · simpa only [A,hn,List.nil_append] using hs a (hzero hn).1
      · exact hs _ (separateHeads_append_right hcu hn)
    · by_cases hn : u=[]
      · simpa only [B,hn,List.nil_append] using hs b (hzero hn).2
      · exact hs _ (separateHeads_append_right hcu hn)
  rw [card_union_of_disjoint hD,card_union_of_disjoint huz,fork_support_card _ _ _ _ hab]
  dsimp [S,C]
  rw [forwardCoords_card,forwardCoords_card]
  omega

theorem support_three_left (s t u a b c : List V) (hu : u≠[])
    (hab : separateHeads (u++a) b) (hca : separateHeads c a) :
    ((forwardCoords s (t++u++a)∪forwardCoords s (t++b))∪forwardCoords s (t++u++c)).card =
      t.length+u.length+a.length+b.length+c.length := by
  simp only [List.append_assoc]
  rw [two_arms_share_stem s t (u++a) b,forwardCoords_append s t (u++c),fwd_union_common]
  let S := forwardCoords s t
  let A := forwardCoords (s++t) (u++a)
  let B := forwardCoords (s++t) b
  let C := forwardCoords (s++t) (u++c)
  have hD : Disjoint S ((A∪B)∪C) := all_disj_right
    (all_disj_right (forwardCoords_append_disjoint s t (u++a)) (forwardCoords_append_disjoint s t b))
    (forwardCoords_append_disjoint s t (u++c))
  have hub : separateHeads (u++c) b := by
    intro huc hb he
    cases u with
    | nil => exact False.elim (hu rfl)
    | cons z zs => exact hab (by simp) hb he
  have hBD : Disjoint B (A∪C) := all_disj_right
    (forwardCoords_siblings _ _ _ hab).symm (forwardCoords_siblings _ _ _ hub).symm
  have he : (A∪B)∪C = B∪(A∪C) := by rw [union_comm A,union_assoc]
  rw [card_union_of_disjoint hD,he,card_union_of_disjoint hBD,
    fork_support_card _ _ _ _ (separateHeads_symm hca)]
  dsimp [S,B]
  rw [forwardCoords_card,forwardCoords_card]
  omega

theorem support_three_right (s t u a b c : List V) (hu : u≠[])
    (hab : separateHeads a (u++b)) (hcb : separateHeads c b) :
    ((forwardCoords s (t++a)∪forwardCoords s (t++u++b))∪forwardCoords s (t++u++c)).card =
      t.length+u.length+a.length+b.length+c.length := by
  rw [union_comm (forwardCoords s (t++a))]
  have hh := support_three_left s t u b a c hu (separateHeads_symm hab) hcb
  omega

#print axioms support_three_stem
#print axioms support_three_left
#print axioms support_three_right
end JSP960.CriticalQuery.Reference.Occurrence
