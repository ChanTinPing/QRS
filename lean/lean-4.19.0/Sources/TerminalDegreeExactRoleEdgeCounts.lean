module

public import TerminalDegreeCanonicalRoleCode
public import TerminalDegreeRootedParentCharges
@[expose] public section

/-!
# Exact rooted degree word resource counts

Every role edge is assigned to its fresh child. The same unordered
physical edge cannot be used for two children. Inducing a rooted
quotient therefore sums only the true backward incidence charges.
The optional defect edge is kept as a separate resource.
-/
namespace JSP960.TerminalDegreeAdaptive
open Finset
noncomputable section

def degreeRoleRow {k m : ℕ} (P : DegreeRolePlan k m) (i : Fin m) : Finset (Fin k×Fin k) :=
  {degreeRoleNormalize (P i).1 (P i).2.1,degreeRoleNormalize (P i).1 (P i).2.2}

theorem degree_role_row_mem_child {k m : ℕ} (P : DegreeRolePlan k m) (i : Fin m)
    (h1 : (P i).2.1<(P i).1) (h2 : (P i).2.2<(P i).1)
    {e : Fin k×Fin k} (he : e∈degreeRoleRow P i) : e.2=(P i).1 := by
  rcases mem_insert.mp he with rfl|he
  · simp [degreeRoleNormalize,max_eq_left h1.le]
  · obtain rfl:=mem_singleton.mp he
    simp [degreeRoleNormalize,max_eq_left h2.le]

theorem degree_role_rows_disjoint {k m : ℕ} (P : DegreeRolePlan k m)
    (hChild : Function.Injective (fun i=>(P i).1))
    (hp : ∀ i,(P i).2.1<(P i).1) (hq : ∀ i,(P i).2.2<(P i).1) :
    ∀ ⦃i j : Fin m⦄,i≠j→Disjoint (degreeRoleRow P i) (degreeRoleRow P j) := by
  intro i j hn
  refine disjoint_left.mpr ?_
  intro e he hE
  exact hn (hChild ((degree_role_row_mem_child P i (hp i) (hq i) he).symm.trans
    (degree_role_row_mem_child P j (hp j) (hq j) hE)))

theorem degree_role_filtered_edge_count {k m : ℕ} (P : DegreeRolePlan k m)
    (hChild : Function.Injective (fun i=>(P i).1))
    (hp : ∀ i,(P i).2.1<(P i).1) (hq : ∀ i,(P i).2.2<(P i).1)
    (keep : Fin k×Fin k→Prop) [DecidablePred keep] :
    ((degreeRoleEdges P).filter keep).card=∑ i,((degreeRoleRow P i).filter keep).card := by
  classical
  have he : (degreeRoleEdges P).filter keep =
      (univ:Finset (Fin m)).biUnion (fun i=>(degreeRoleRow P i).filter keep) := by
    ext e
    simp only [degreeRoleEdges,degreeRoleRow,mem_filter,mem_biUnion,mem_univ,true_and]
    constructor
    · rintro ⟨⟨i,hi⟩,hk⟩
      exact ⟨i,hi,hk⟩
    · rintro ⟨i,hi,hk⟩
      exact ⟨⟨i,hi⟩,hk⟩
  rw [he,card_biUnion]
  intro i hi j hj hij
  exact Disjoint.mono (filter_subset _ _) (filter_subset _ _)
    (degree_role_rows_disjoint P hChild hp hq hij)

theorem degree_role_edge_count_exact {k m : ℕ} (P : DegreeRolePlan k m)
    (hChild : Function.Injective (fun i=>(P i).1))
    (hp : ∀ i,(P i).2.1<(P i).1) (hq : ∀ i,(P i).2.2<(P i).1)
    (hDistinct : ∀ i,(P i).2.1≠(P i).2.2) :
    (degreeRoleEdges P).card=2*m := by
  classical
  have h := degree_role_filtered_edge_count P hChild hp hq (fun _=>True)
  have hUniv (S : Finset (Fin k×Fin k)) : S.filter (fun _=>True)=S := by ext; simp
  simp_rw [hUniv] at h
  have hRow (i : Fin m) : (degreeRoleRow P i).card=2 := by
    have hd : degreeRoleNormalize (P i).1 (P i).2.1≠degreeRoleNormalize (P i).1 (P i).2.2 := by
      simp [degreeRoleNormalize,min_eq_right (hp i).le,min_eq_right (hq i).le,
        max_eq_left (hp i).le,max_eq_left (hq i).le,hDistinct i]
    simp [degreeRoleRow,hd]
  rw [h]
  simp [hRow,mul_comm]

#print axioms degree_role_filtered_edge_count
#print axioms degree_role_edge_count_exact
end
end JSP960.TerminalDegreeAdaptive
