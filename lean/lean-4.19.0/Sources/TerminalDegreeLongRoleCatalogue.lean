module

public import TerminalDegreeRootedParentCharges
@[expose] public section

/-! The long old-label suffix has B frozen boundary positions, L freely
labelled births, and one final frozen marker. This fixes the full
rooted quotient roster independently of any exposed subtemplate. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset
noncomputable section

def degreeLongRootRoles (B L : ℕ) : Finset (Fin (B+L+1)) :=
  univ.filter (fun j=>j.val<B ∨ j.val=B+L)

def degreeLongBirthRole (B L : ℕ) (i : Fin (L+1)) : Fin (B+L+1) :=
  ⟨B+i.val,by have hb := i.2; omega⟩

def degreeLongInterior (B L : ℕ) (i : ℕ) (hi : i<L) : Fin (B+L+1) :=
  degreeLongBirthRole B L ⟨i,by omega⟩

def degreeLongSelected (B L : ℕ) (F : Finset (Fin (B+L+1))) : Finset ℕ :=
  (range L).filter (fun i=>∃ hi : i<L, degreeLongInterior B L i hi∈F)

theorem degree_long_interior_not_root (B L : ℕ) {i : ℕ} (hi : i<L) :
    degreeLongInterior B L i hi∉degreeLongRootRoles B L := by
  simp [degreeLongInterior,degreeLongBirthRole,degreeLongRootRoles]
  omega

theorem degree_long_selected_iff (B L : ℕ) (F : Finset (Fin (B+L+1)))
    {i : ℕ} (hi : i<L) :
    i∈degreeLongSelected B L F↔degreeLongInterior B L i hi∈F := by
  classical
  unfold degreeLongSelected
  rw [mem_filter,mem_range]
  constructor
  · rintro ⟨_,j,hj⟩
    exact hj
  · intro h
    exact ⟨hi,hi,h⟩

theorem degree_long_free_roles_index (B L : ℕ) (F : Finset (Fin (B+L+1)))
    (hF : F⊆univ \ degreeLongRootRoles B L) :
    ∃ f : F→degreeLongSelected B L F,
      Function.Bijective f ∧ ∀ v,(f v).val=v.val.val-B := by
  classical
  have hRange (v : F) : v.val.val-B<L := by
    have hO := (mem_sdiff.mp (hF v.2)).2
    simp only [degreeLongRootRoles,mem_filter,mem_univ,true_and,not_or] at hO
    have hb := v.val.2; omega
  let f (v : F) : degreeLongSelected B L F := ⟨v.val.val-B,by
    apply (degree_long_selected_iff B L F (hRange v)).mpr
    have hh : degreeLongInterior B L (v.val.val-B) (hRange v)=v.val := by
      apply Fin.ext
      have hO := (mem_sdiff.mp (hF v.2)).2
      simp only [degreeLongRootRoles,mem_filter,mem_univ,true_and,not_or] at hO
      simp only [degreeLongInterior,degreeLongBirthRole]
      omega
    rw [hh]; exact v.2⟩
  have hI : Function.Injective f := by
    intro u v h
    apply Subtype.ext
    apply Fin.ext
    have hEq := congrArg Subtype.val h
    have hu := (mem_sdiff.mp (hF u.2)).2
    have hv := (mem_sdiff.mp (hF v.2)).2
    simp only [degreeLongRootRoles,mem_filter,mem_univ,true_and,not_or] at hu hv
    change u.val.val-B=v.val.val-B at hEq
    omega
  have hS : Function.Surjective f := by
    intro j
    have hJ := mem_range.mp (mem_filter.mp j.2).1
    let v : F := ⟨degreeLongInterior B L j.val hJ,
      (degree_long_selected_iff B L F hJ).mp j.2⟩
    refine ⟨v,Subtype.ext ?_⟩
    simp [f,v,degreeLongInterior,degreeLongBirthRole]
  exact ⟨f,⟨hI,hS⟩,fun _=>rfl⟩

theorem degree_long_rooted_role_card (B L : ℕ) (F : Finset (Fin (B+L+1)))
    (hF : F⊆univ \ degreeLongRootRoles B L) :
    (degreeLongSelected B L F).card=F.card := by
  obtain ⟨f,hf,_⟩:=degree_long_free_roles_index B L F hF
  simpa only [Fintype.card_coe] using (Fintype.card_congr (Equiv.ofBijective f hf)).symm

theorem degree_long_selected_proper (B L : ℕ) (F : Finset (Fin (B+L+1)))
    (hF : F⊆univ \ degreeLongRootRoles B L) (hProper : F≠univ \ degreeLongRootRoles B L) :
    degreeLongSelected B L F≠range L := by
  intro hh
  apply hProper
  apply Subset.antisymm hF
  intro j hj
  have hO := (mem_sdiff.mp hj).2
  simp only [degreeLongRootRoles,mem_filter,mem_univ,true_and,not_or] at hO
  have hJ : j.val-B<L := by have hb := j.2; omega
  have hi := (degree_long_selected_iff B L F hJ).mp
    (show j.val-B∈degreeLongSelected B L F from hh.symm ▸ mem_range.mpr hJ)
  have he : degreeLongInterior B L (j.val-B) hJ=j := by
    apply Fin.ext
    simp only [degreeLongInterior,degreeLongBirthRole]
    omega
  rwa [he] at hi

#print axioms degree_long_rooted_role_card
#print axioms degree_long_selected_proper
end
end JSP960.TerminalDegreeAdaptive
