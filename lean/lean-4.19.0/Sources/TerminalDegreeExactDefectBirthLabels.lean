module

public import BookSingleSurvivalActualShapeLabels
@[expose] public section

/-! Retain exact pre-extra birth owners and exclude all frozen seed
vertices from the actual selected physical labels. -/
namespace JSP960.TerminalDegreeAdaptive
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival Catalog Visits BirthLedger OwnerLedger Chronological CanonicalDefect
open ScaffoldClosure SeedOrigin ActualShapeLabels
open scoped List
universe u
noncomputable section
variable {Root : Type u} {g : Graph} {os : List Offer} {L : Nat}
local instance : DecidableEq Offer := Classical.decEq _
local instance : DecidableEq (Address Root g os L) := Classical.decEq _

theorem degree_actual_birth_labels_with_seed
    (hinit : ∀ T ∈ os, Eligible g T) (roots : Call Root g os L → Prop)
    {rev : List (Event (Op Root g os L))} {q : Op Root g os L}
    (G : ExtraAt (spec hinit roots) rev q)
    (seed : Finset Edge) (U : Finset Nat) (hOrigin : Origin seed U G.before.state)
    (hInitial : ∀ v∈U,v∈G.before.state.known ∧ G.before.state.data.rank v=0)
    (A : Finset (Address Root g os L))
    (hRoster : ∀ a ∈ A, a ≠ q.1 → ∃ o : Op Root g os L,
      o.1 = a ∧ .enter o ∈ rev ∧ o ∈ words rev)
    (hOther : G.before.state.data.rank G.y = 0 ∨
      ∃ h : 0 < G.before.state.data.rank G.y, (G.before.owners.birth G.y h).occ.1 ∈ A) :
    ∃ labels : Address Root g os L → Nat,
      labels q.1 = G.z ∧ Set.InjOn labels (↑A : Set (Address Root g os L)) ∧
      (∀ a ∈ A, BornOver a (labels a)) ∧
      G.y ∈ U ∪ A.image labels ∧
      (∀ o∈A,labels o∉U) ∧
      (∀ o∈A.erase q.1,∃ h : 0<G.before.state.data.rank (labels o),
        (G.before.owners.birth (labels o) h).occ.1=o) := by
  classical
  let S := G.before
  have hOld (a : {a // a ∈ A.erase q.1}) :
      ∃ (z : Nat) (hz : 0 < S.state.data.rank z),
        (S.owners.birth z hz).occ.1 = a.1 ∧ BornOver a.1 z := by
    obtain ⟨hne,ha⟩ := Finset.mem_erase.mp a.2
    obtain ⟨o,ho,hEntry,hRead⟩ := hRoster a.1 ha hne
    obtain ⟨z,hz,hOcc,hB⟩ := chronological_bornOver hinit roots S o hEntry hRead
    exact ⟨z,hz,(congrArg Subtype.val hOcc).trans ho,ho ▸ hB⟩
  choose z hz hPos hBorn using hOld
  let labels : Address Root g os L → Nat := fun a =>
    if ha : a ∈ A.erase q.1 then z ⟨a,ha⟩ else G.z
  have hlabel : labels q.1 = G.z := by simp [labels]
  have hadd (a : Address Root g os L) (ha : a ∈ A.erase q.1) :
      labels a = z ⟨a,ha⟩ := dite_eq_left ha
  have hno (a : {a // a ∈ A.erase q.1}) : z a ≠ G.z :=
    fun hh => G.zNew (hh ▸ S.owners.rankKnown (z a) (hz a))
  refine ⟨labels,hlabel,?_ ,?_ ,?_,?_,?_⟩
  · intro a ha b hb heq
    change a ∈ A at ha
    change b ∈ A at hb
    by_cases hA : a = q.1
    · subst a
      by_cases hB : b = q.1
      · exact hB.symm
      · have hp := Finset.mem_erase.mpr ⟨hB,hb⟩
        rw [hlabel,hadd b hp] at heq
        exact (hno ⟨b,hp⟩ heq.symm).elim
    · have hp := Finset.mem_erase.mpr ⟨hA,ha⟩
      by_cases hB : b = q.1
      · subst b
        rw [hadd a hp,hlabel] at heq
        exact (hno ⟨a,hp⟩ heq).elim
      · have hq' := Finset.mem_erase.mpr ⟨hB,hb⟩
        rw [hadd a hp,hadd b hq'] at heq
        let getOcc (w : Nat) : Option (Address Root g os L) :=
          if h : 0 < S.state.data.rank w then some (S.owners.birth w h).occ.1 else none
        have hh := congrArg getOcc heq
        apply Option.some.inj
        simpa only [getOcc,dite_eq_left (hz ⟨a,hp⟩),dite_eq_left (hz ⟨b,hq'⟩),
          hPos ⟨a,hp⟩,hPos ⟨b,hq'⟩] using hh
  · intro a ha
    by_cases hh : a = q.1
    · subst a
      rw [hlabel]
      exact defective_bornOver hinit roots G
    · have hp := Finset.mem_erase.mpr ⟨hh,ha⟩
      rw [hadd a hp]
      exact hBorn ⟨a,hp⟩
  · rcases hOther with hh | ⟨hy,hmem⟩
    · exact Finset.mem_union_left _ (hOrigin.2 _ G.yOld hh)
    · let a := (S.owners.birth G.y hy).occ
      have hNe : a.1 ≠ q.1 := by
        intro hh
        have hqEq : a = q := Subtype.ext hh
        have hv := (S.owners.birth G.y hy).vertices
        rw [show (S.owners.birth G.y hy).occ = a by rfl,hqEq,G.vertices] at hv
        have hZ : G.z ∈ ({(S.owners.birth G.y hy).a,(S.owners.birth G.y hy).b,G.y} : Finset Nat) :=
          hv ▸ (by simp)
        apply G.zNew
        simp only [Finset.mem_insert,Finset.mem_singleton] at hZ
        rcases hZ with hh | hh | hh
        · exact hh.symm ▸ (S.owners.birth G.y hy).aOld
        · exact hh.symm ▸ (S.owners.birth G.y hy).bOld
        · exact hh.symm ▸ G.yOld
      have hp : a.1 ∈ A.erase q.1 := Finset.mem_erase.mpr ⟨hNe,hmem⟩
      have hEq : (S.owners.birth (z ⟨a.1,hp⟩) (hz ⟨a.1,hp⟩)).occ =
          (S.owners.birth G.y hy).occ := Subtype.ext (hPos ⟨a.1,hp⟩)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨a.1,hmem,(hadd a.1 hp).trans (same_recorded_birth S.owners _ _ hEq)⟩)
  · intro o ho hU
    by_cases he : o=q.1
    · subst o
      exact G.zNew (hInitial _ (hlabel ▸ hU)).1
    · have hx:=Finset.mem_erase.mpr ⟨he,ho⟩
      rw [hadd o hx] at hU
      exact (Nat.ne_of_gt (hz ⟨o,hx⟩)) (hInitial _ hU).2
  · intro o ho
    rw [hadd o ho]
    exact ⟨hz ⟨o,ho⟩,hPos ⟨o,ho⟩⟩

#print axioms degree_actual_birth_labels_with_seed
end
end JSP960.TerminalDegreeAdaptive
