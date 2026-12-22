module

public import TerminalDegreeShortQuotient
@[expose] public section

/-! Exact edge roster of a short positive route. Its initial seed edge
is retained as a tested edge, unlike the two fixed endpoints in the
long suffix. The only removable root-internal edge is (root,marker). -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalTerminalLaw
noncomputable section

def degreeShortRoot (m : ℕ) : Fin (m+3) := 0
def degreeShortSeed (m : ℕ) : Fin (m+3) := ⟨1,by omega⟩
def degreeShortMark (m : ℕ) : Fin (m+3) := Fin.last (m+2)

def degreeShortBaseEdges {m : ℕ} (P : DegreeRolePlan (m+3) (m+1)) :
    Finset (Fin (m+3)×Fin (m+3)) :=
  insert (degreeShortRoot m,degreeShortSeed m) (degreeRoleEdges P)

def degreeShortEdges {m : ℕ} (P : DegreeRolePlan (m+3) (m+1)) :
    Finset (Fin (m+3)×Fin (m+3)) :=
  (degreeShortBaseEdges P).erase (degreeShortRoot m,degreeShortMark m)

def degreeShortRootRoles (m : ℕ) : Finset (Fin (m+3)) :=
  {degreeShortRoot m,degreeShortMark m}

def degreeShortBoundary {m : ℕ} (P : DegreeRolePlan (m+3) (m+1)) : ℕ :=
  if (degreeShortRoot m,degreeShortMark m)∈degreeShortBaseEdges P then 1 else 0

theorem degree_role_edges_orientation {k m : ℕ} (P : DegreeRolePlan k m)
    (h1 : ∀ i,(P i).2.1<(P i).1) (h2 : ∀ i,(P i).2.2<(P i).1)
    (e : Fin k×Fin k) (he : e∈degreeRoleEdges P) : e.1<e.2 := by
  classical
  obtain ⟨i,_,hV⟩:=mem_biUnion.mp he
  rcases mem_insert.mp hV with eq|eq
  · rw [eq]
    simp [degreeRoleNormalize,min_eq_right (h1 i).le,max_eq_left (h1 i).le,h1 i]
  · rw [mem_singleton.mp eq]
    simp [degreeRoleNormalize,min_eq_right (h2 i).le,max_eq_left (h2 i).le,h2 i]

theorem degree_short_seed_not_birth {m : ℕ} (P : DegreeRolePlan (m+3) (m+1))
    (hChild : ∀ i,(P i).1.val=2+i.val) (h1 : ∀ i,(P i).2.1<(P i).1)
    (h2 : ∀ i,(P i).2.2<(P i).1) {e : Fin (m+3)×Fin (m+3)}
    (he : e∈degreeRoleEdges P) : e.2≠degreeShortSeed m := by
  classical
  intro heq
  obtain ⟨i,_,hV⟩:=mem_biUnion.mp he
  change e∈degreeRoleRow P i at hV
  have hv := congrArg Fin.val (heq.symm.trans (degree_role_row_mem_child P i (h1 i) (h2 i) hV))
  rw [hChild] at hv
  change 1=2+i.val at hv
  omega

theorem degree_short_base_indegree {m : ℕ} (P : DegreeRolePlan (m+3) (m+1))
    (hChild : ∀ i,(P i).1.val=2+i.val) (h1 : ∀ i,(P i).2.1<(P i).1)
    (h2 : ∀ i,(P i).2.2<(P i).1) (v : Fin (m+3)) :
    #({e∈degreeShortBaseEdges P | e.2=v})≤2 := by
  classical
  let S := {e∈degreeShortBaseEdges P | e.2=v}
  change S.card≤2
  by_cases hSeed : v=degreeShortSeed m
  · have hs : S⊆{(degreeShortRoot m,degreeShortSeed m)} := by
      intro e he
      obtain ⟨hE,hV⟩:=mem_filter.mp he
      rcases mem_insert.mp hE with he|he
      · exact mem_singleton.mpr he
      · exact (degree_short_seed_not_birth P hChild h1 h2 he (hV.trans hSeed)).elim
    exact (card_le_card hs).trans (by simp)
  · by_cases hi : ∃ i,(P i).1=v
    · obtain ⟨i,hi⟩:=hi
      have hs : S⊆degreeRoleRow P i := by
        intro e he
        obtain ⟨hE,hV⟩:=mem_filter.mp he
        rcases mem_insert.mp hE with he|he
        · exact (hSeed (hV.symm.trans (congrArg Prod.snd he))).elim
        · obtain ⟨j,_,hJ⟩:=mem_biUnion.mp he
          change e∈degreeRoleRow P j at hJ
          have h := (degree_role_row_mem_child P j (h1 j) (h2 j) hJ).symm.trans (hV.trans hi.symm)
          have hL := congrArg Fin.val h
          rw [hChild,hChild] at hL
          have hEq : j=i := by apply Fin.ext; omega
          rwa [hEq] at hJ
      apply (card_le_card hs).trans
      unfold degreeRoleRow
      exact (card_insert_le _ _).trans (by simp)
    · have h0 : S=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨hE,hV⟩:=mem_filter.mp he
        rcases mem_insert.mp hE with he|he
        · exact hSeed (hV.symm.trans (congrArg Prod.snd he))
        · obtain ⟨j,_,hJ⟩:=mem_biUnion.mp he
          exact hi ⟨j,(degree_role_row_mem_child P j (h1 j) (h2 j) hJ).symm.trans hV⟩
      simp [h0]

theorem degree_short_edge_roster {m : ℕ} (P : DegreeRolePlan (m+3) (m+1))
    (hChild : ∀ i,(P i).1.val=2+i.val) (h1 : ∀ i,(P i).2.1<(P i).1)
    (h2 : ∀ i,(P i).2.2<(P i).1) (hD : ∀ i,(P i).2.1≠(P i).2.2) :
    (degreeShortEdges P).card=2*(m+1)+1-degreeShortBoundary P := by
  classical
  have hI : Function.Injective (fun i=>(P i).1) := by
    intro i j h
    have hh : (P i).1.val=(P j).1.val := congrArg Fin.val h
    rw [hChild,hChild] at hh
    apply Fin.ext
    omega
  have hSeed : (degreeShortRoot m,degreeShortSeed m)∉degreeRoleEdges P :=
    fun h=>degree_short_seed_not_birth P hChild h1 h2 h rfl
  have hb : (degreeShortBaseEdges P).card=2*(m+1)+1 := by
    unfold degreeShortBaseEdges
    rw [card_insert_of_notMem hSeed,degree_role_edge_count_exact P hI h1 h2 hD]
  unfold degreeShortEdges degreeShortBoundary
  by_cases he : (degreeShortRoot m,degreeShortMark m)∈degreeShortBaseEdges P
  · rw [ite_eq_left he,←hb]
    have hh := card_erase_add_one he
    omega
  · rw [ite_eq_right he,erase_eq_of_notMem he,hb,Nat.sub_zero]

theorem degree_short_last_indegree {m : ℕ} (P : DegreeRolePlan (m+3) (m+1))
    (hChild : ∀ i,(P i).1.val=2+i.val) (h1 : ∀ i,(P i).2.1<(P i).1)
    (h2 : ∀ i,(P i).2.2<(P i).1) :
    #({e∈degreeShortEdges P | e.2=degreeShortMark m})≤2-degreeShortBoundary P := by
  classical
  let f (e : Fin (m+3)×Fin (m+3)) := e.2=degreeShortMark m
  let x := (degreeShortRoot m,degreeShortMark m)
  let E := degreeShortBaseEdges P
  have hSet : {e∈E.erase x | f e}=({e∈E | f e}).erase x := by ext e; simp; tauto
  change #({e∈E.erase x | f e})≤2-(if x∈E then 1 else 0)
  rw [hSet]
  have hB := degree_short_base_indegree P hChild h1 h2 (degreeShortMark m)
  by_cases he : x∈E
  · rw [ite_eq_left he]
    have hx : x∈{e∈E | f e} := mem_filter.mpr ⟨he,rfl⟩
    have hC := card_erase_add_one hx
    change #({e∈E | f e})≤2 at hB
    omega
  · rw [ite_eq_right he,erase_eq_of_notMem (fun h=>he (mem_filter.mp h).1),Nat.sub_zero]
    exact hB

#print axioms degree_short_edge_roster
#print axioms degree_short_last_indegree
end
end JSP960.TerminalDegreeAdaptive
