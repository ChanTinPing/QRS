module

public import TerminalDegreeLongRoleIncidences
public import TerminalDegreeChronologicalRoleCode
@[expose] public section

/-! The actual chronological recipe for the long old-mark case satisfies
the literal exposed-edge proper-rooted-quotient count, with no
unaccounted root-internal or exposed edge. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalTerminalLaw JSP960.BookJointSurvival.Timeline
noncomputable section

theorem degree_long_role_actual_quotient
    {B L : ℕ} (hL : 0<L) (P : DegreeRolePlan (B+L+1) (L+1))
    (hChild : ∀ i,(P i).1=degreeLongBirthRole B L i)
    (hp : ∀ i,(P i).2.1<(P i).1) (hq : ∀ i,(P i).2.2<(P i).1)
    (hDistinct : ∀ i,(P i).2.1≠(P i).2.2)
    (hPrev : ∀ i,0 < i.val→(P i).2.1.val=B+i.val-1 ∨ (P i).2.2.val=B+i.val-1)
    (F : Finset (Fin (B+L+1))) (hF : F⊆univ \ degreeLongRootRoles B L)
    (hProper : F≠univ \ degreeLongRootRoles B L) :
    let R := degreeLongRootRoles B L
    (exposedTestEdges (degreeRoleTestEdges P R) R F).card≤
      2*F.card+1-(degreeBoundaryCharge (degreeLongParentIndex (P (Fin.last L)).2.1)+
      degreeBoundaryCharge (degreeLongParentIndex (P (Fin.last L)).2.2)) := by
  classical
  dsimp only
  let R := degreeLongRootRoles B L
  let A := degreeLongSelected B L F
  let p (j : ℕ) : Option ℕ :=
    if h : j<L+1 then degreeLongParentIndex (P ⟨j,h⟩).2.1 else none
  let q (j : ℕ) : Option ℕ :=
    if h : j<L+1 then degreeLongParentIndex (P ⟨j,h⟩).2.2 else none
  have hA : A⊆range L := filter_subset _ _
  have hA' : A≠range L := degree_long_selected_proper B L F hF hProper
  have hPI : ∀ j∈insert L A,0<j→p j=some (j-1) ∨ q j=some (j-1) := by
    intro j hj hj0
    have hjB : j<L+1 := by
      rcases mem_insert.mp hj with rfl|hh
      · omega
      · have := mem_range.mp (hA hh)
        omega
    rcases hPrev ⟨j,hjB⟩ hj0 with h1|h2
    · left
      unfold p degreeLongParentIndex
      simp only [dif_pos hjB,Fin.val_mk] at *
      have hB : ¬(P ⟨j,hjB⟩).2.1.val<B := by omega
      rw [if_neg hB,h1]
      congr 1
      omega
    · right
      unfold q degreeLongParentIndex
      simp only [dif_pos hjB,Fin.val_mk] at *
      have hB : ¬(P ⟨j,hjB⟩).2.2.val<B := by omega
      rw [if_neg hB,h2]
      congr 1
      omega
  have hi : Function.Injective (fun i=>(P i).1) := by
    intro i j h
    change (P i).1=(P j).1 at h
    rw [hChild i,hChild j] at h
    apply Fin.ext
    have hm := congrArg Fin.val h
    change B+i.val=B+j.val at hm
    omega
  rw [degree_role_exposed_charge_sum P hi hp hq hDistinct R F,Fin.sum_univ_castSucc]
  have hRows : (∑ i : Fin L,(degreeRoleExposedCharge R F (P i.castSucc).2.1 (P i.castSucc).1+
      degreeRoleExposedCharge R F (P i.castSucc).2.2 (P i.castSucc).1)) =
      ∑ j∈A,(degreeParentCharge A (p j)+degreeParentCharge A (q j)) := by
    calc
      _ = ∑ i : Fin L,if i.val∈A then
            degreeParentCharge A (p i.val)+degreeParentCharge A (q i.val) else 0 := by
        apply sum_congr rfl
        intro i _
        have hi' : i.castSucc.val<L := i.2
        have hh1 := degree_long_free_parent_row_charge F hi' (P i.castSucc).2.1
          (by simpa only [hChild i.castSucc] using hp i.castSucc)
        have hh2 := degree_long_free_parent_row_charge F hi' (P i.castSucc).2.2
          (by simpa only [hChild i.castSucc] using hq i.castSucc)
        rw [hChild i.castSucc,hh1,hh2]
        have hI : i.val<L+1 := by have hb := i.2; omega
        by_cases hSel : i.val∈A <;> simp [A,hSel,p,q,hI]
        rfl
      _ = ∑ j∈range L,if j∈A then
            degreeParentCharge A (p j)+degreeParentCharge A (q j) else 0 := by
        exact Fin.sum_univ_eq_sum_range (fun j=>if j∈A then
          degreeParentCharge A (p j)+degreeParentCharge A (q j) else 0) L
      _ = _ := by
        rw [←sum_filter]
        congr 1
        ext j
        exact ⟨fun hj=>(mem_filter.mp hj).2,fun hj=>mem_filter.mpr ⟨hA hj,hj⟩⟩
  have hpM := degree_long_marked_parent_row_charge F (P (Fin.last L)).2.1
    (by simpa only [hChild (Fin.last L)] using hp (Fin.last L))
  have hqM := degree_long_marked_parent_row_charge F (P (Fin.last L)).2.2
    (by simpa only [hChild (Fin.last L)] using hq (Fin.last L))
  rw [hRows]
  dsimp only [R]
  simp only [hChild (Fin.last L),hpM,hqM]
  rw [←degree_long_rooted_role_card B L F hF]
  have hRoot := degree_long_rooted_parent_charge hL A hA hA' p q hPI
  have hLL : L<L+1 := by omega
  have hm : (⟨L,hLL⟩ : Fin (L+1))=Fin.last L := by apply Fin.ext; rfl
  simpa [p,q,A,hm] using hRoot

#print axioms degree_long_role_actual_quotient
end
end JSP960.TerminalDegreeAdaptive
