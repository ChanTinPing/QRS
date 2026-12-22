module

public import TerminalDegreeLongRoleCatalogue
public import TerminalDegreeExposedRoleRows
@[expose] public section

/-! The actual exposed-test filter and the parent-budget notation
agree on every chronological row of a frozen-marker suffix. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset
noncomputable section

def degreeLongParentIndex {B L : ℕ} (p : Fin (B+L+1)) : Option ℕ :=
  if p.val<B then none else some (p.val-B)

theorem degree_long_parent_free_of_not_boundary {B L : ℕ}
    (F : Finset (Fin (B+L+1))) {p : Fin (B+L+1)}
    (hp : p.val<B+L) (hB : ¬p.val<B) :
    (degreeLongParentIndex p)=some (p.val-B) ∧ p∉degreeLongRootRoles B L ∧
      (p∈F↔p.val-B∈degreeLongSelected B L F) := by
  classical
  have hi : p.val-B<L:=by omega
  have hE : degreeLongInterior B L (p.val-B) hi=p := by
    apply Fin.ext
    simp only [degreeLongInterior,degreeLongBirthRole]
    omega
  refine ⟨ite_eq_right hB,?_,?_⟩
  · simp [degreeLongRootRoles,hB]
    omega
  · rw [degree_long_selected_iff B L F hi,hE]

theorem degree_long_free_parent_row_charge {B L : ℕ}
    (F : Finset (Fin (B+L+1))) {i : Fin (L+1)} (hi : i.val<L)
    (p : Fin (B+L+1)) (hp : p<degreeLongBirthRole B L i) :
    degreeRoleExposedCharge (degreeLongRootRoles B L) F p (degreeLongBirthRole B L i) =
      if i.val∈degreeLongSelected B L F
      then degreeParentCharge (degreeLongSelected B L F) (degreeLongParentIndex p)
      else 0 := by
  classical
  let R := degreeLongRootRoles B L
  let c := degreeLongBirthRole B L i
  let A := degreeLongSelected B L F
  have hC : c∉R := degree_long_interior_not_root B L hi
  have hf : i.val∈A↔c∈F := degree_long_selected_iff B L F hi
  change p.val<B+i.val at hp
  have hp' : p.val<B+L:=by omega
  change degreeRoleExposedCharge R F p c =
    if i.val∈A then degreeParentCharge A (degreeLongParentIndex p) else 0
  simp only [hf]
  by_cases hB : p.val<B
  · have hPin : p∈R := by simp [R,degreeLongRootRoles,hB]
    simp [degreeRoleExposedCharge,degreeLongParentIndex,degreeParentCharge,hB,hPin,hC]
  · obtain ⟨hP,hR,hF⟩:=degree_long_parent_free_of_not_boundary F hp' hB
    change p∉R at hR
    change (p∈F↔p.val-B∈A) at hF
    rw [hP]
    by_cases hc : c∈F <;> by_cases hpf : p∈F <;>
      simp [degreeRoleExposedCharge,degreeParentCharge,hC,hR,hc,hpf,←hF]

theorem degree_long_marked_parent_row_charge {B L : ℕ}
    (F : Finset (Fin (B+L+1))) (p : Fin (B+L+1))
    (hp : p<degreeLongBirthRole B L (Fin.last L)) :
    degreeRoleExposedCharge (degreeLongRootRoles B L) F p
      (degreeLongBirthRole B L (Fin.last L)) =
      degreeMarkedParentCharge (degreeLongSelected B L F) (degreeLongParentIndex p) := by
  classical
  let R := degreeLongRootRoles B L
  let c := degreeLongBirthRole B L (Fin.last L)
  let A := degreeLongSelected B L F
  have hc : c∈R := by simp [c,R,degreeLongRootRoles,degreeLongBirthRole]
  change p.val<B+L at hp
  change degreeRoleExposedCharge R F p c=degreeMarkedParentCharge A (degreeLongParentIndex p)
  by_cases hB : p.val<B
  · have hPin : p∈R := by simp [R,degreeLongRootRoles,hB]
    simp [degreeRoleExposedCharge,degreeLongParentIndex,degreeMarkedParentCharge,hB,hPin,hc]
  · obtain ⟨hP,hR,hF⟩:=degree_long_parent_free_of_not_boundary F hp hB
    change p∉R at hR
    change (p∈F↔p.val-B∈A) at hF
    rw [hP]
    by_cases hPf : p∈F <;> simp [degreeRoleExposedCharge,degreeMarkedParentCharge,hc,hR,hPf,←hF]

#print axioms degree_long_free_parent_row_charge
#print axioms degree_long_marked_parent_row_charge
end
end JSP960.TerminalDegreeAdaptive
