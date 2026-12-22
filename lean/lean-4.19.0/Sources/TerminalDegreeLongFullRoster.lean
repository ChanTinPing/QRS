module

public import TerminalDegreeLongRoleIncidences
public import TerminalDegreeActualRoleEmbedding
@[expose] public section

/-! The complete roster and exact positive-edge count for a long
frozen-target route, independent from its proper-quotient bound. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalTerminalLaw JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM
noncomputable section

def degreeLongMarkerBoundary {B L : ℕ} (P : DegreeRolePlan (B+L+1) (L+1)) : ℕ :=
  degreeBoundaryCharge (degreeLongParentIndex (P (Fin.last L)).2.1)+
  degreeBoundaryCharge (degreeLongParentIndex (P (Fin.last L)).2.2)

theorem degree_long_full_free_roles (B L : ℕ) :
    (univ \ degreeLongRootRoles B L).card=L := by
  classical
  rw [←degree_long_rooted_role_card B L _ (Subset.refl _)]
  have hS : degreeLongSelected B L (univ \ degreeLongRootRoles B L)=range L := by
    ext i
    by_cases hi : i<L
    · simp only [mem_range,hi,iff_true]
      exact (degree_long_selected_iff B L _ hi).mpr
        (mem_sdiff.mpr ⟨mem_univ _,degree_long_interior_not_root B L hi⟩)
    · simp [degreeLongSelected,hi]
  rw [hS,card_range]

theorem degree_full_exposed {α : Type*} [Fintype α] [DecidableEq α]
    (R : Finset α) (E : Finset (α×α)) :
    exposedTestEdges E R (univ \ R)=E := by
  have hU : R ∪ (univ \ R) = univ := by ext x; simp
  simp [exposedTestEdges,hU]

theorem degree_long_marked_boundary_at_most_one {B L : ℕ} (hL : 0<L)
    (P : DegreeRolePlan (B+L+1) (L+1))
    (hLast : (P (Fin.last L)).2.1.val=B+L-1 ∨ (P (Fin.last L)).2.2.val=B+L-1) :
    degreeLongMarkerBoundary P≤1 := by
  rcases hLast with hw|hw
  · have hB : ¬ (P (Fin.last L)).2.1.val<B := by omega
    simp only [degreeLongMarkerBoundary,degreeLongParentIndex,ite_eq_right hB,
      degreeBoundaryCharge,Option.some_ne_none,ite_false,zero_add]
    split <;> simp
  · have hB : ¬ (P (Fin.last L)).2.2.val<B := by omega
    simp only [degreeLongMarkerBoundary,degreeLongParentIndex,ite_eq_right hB,
      degreeBoundaryCharge,Option.some_ne_none,ite_false,add_zero]
    split <;> simp

theorem degree_long_full_edge_card {B L : ℕ} (P : DegreeRolePlan (B+L+1) (L+1))
    (hChild : ∀ i,(P i).1=degreeLongBirthRole B L i)
    (hp : ∀ i,(P i).2.1<(P i).1) (hq : ∀ i,(P i).2.2<(P i).1)
    (hD : ∀ i,(P i).2.1≠(P i).2.2) :
    (degreeRoleTestEdges P (degreeLongRootRoles B L)).card=
      2*(L+1)-degreeLongMarkerBoundary P := by
  classical
  let R := degreeLongRootRoles B L
  have hC : Function.Injective (fun i=>(P i).1) := by
    intro i j h
    change (P i).1=(P j).1 at h
    rw [hChild i,hChild j] at h
    apply Fin.ext
    have h' := congrArg Fin.val h
    change B+i.val=B+j.val at h'
    omega
  have hU : R ∪ (univ \ R) = univ := by ext x; simp
  have hFull (u v : Fin (B+L+1)) : degreeRoleExposedCharge R (univ \ R) u v =
      if u∈R ∧ v∈R then 0 else 1 := by
    unfold degreeRoleExposedCharge
    by_cases h : u∈R ∧ v∈R <;> simp [hU,h]
  have hFree (i : Fin L) : (P i.castSucc).1∉R := by
    rw [hChild]
    exact degree_long_interior_not_root B L i.2
  have hLast : (P (Fin.last L)).1∈R := by
    rw [hChild]
    simp [R,degreeLongRootRoles,degreeLongBirthRole]
  have hc (x : Fin (B+L+1)) (hx : x<(P (Fin.last L)).1) :
      (if x∈R then 0 else 1)+degreeBoundaryCharge (degreeLongParentIndex (L:=L) x)=1 := by
    rw [hChild] at hx
    change x.val<B+L at hx
    by_cases hb : x.val<B
    · simp [R,degreeLongRootRoles,degreeLongParentIndex,degreeBoundaryCharge,hb]
    · have hEq : x.val≠B+L := by omega
      simp [R,degreeLongRootRoles,degreeLongParentIndex,degreeBoundaryCharge,hb,hEq]
  calc
    _=(exposedTestEdges (degreeRoleTestEdges P R) R (univ \ R)).card := by
      rw [degree_full_exposed]
    _=2*(L+1)-degreeLongMarkerBoundary P := by
      rw [degree_role_exposed_charge_sum P hC hp hq hD R _,Fin.sum_univ_castSucc]
      simp_rw [hFull]
      have hS : (∑ i : Fin L, ((if (P i.castSucc).2.1∈R ∧ (P i.castSucc).1∈R
                  then 0 else 1)+(if (P i.castSucc).2.2∈R ∧ (P i.castSucc).1∈R
                  then 0 else 1)) : ℕ) = 2*L := by
        simp [hFree]
        omega
      rw [hS]
      simp only [hLast,and_true]
      have h1 := hc (P (Fin.last L)).2.1 (hp (Fin.last L))
      have h2 := hc (P (Fin.last L)).2.2 (hq (Fin.last L))
      unfold degreeLongMarkerBoundary
      omega

#print axioms degree_long_full_free_roles
#print axioms degree_long_full_edge_card
end
end JSP960.TerminalDegreeAdaptive
