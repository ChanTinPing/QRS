module

public import CriticalQueryTrueResidualSimplePathsOneAnchorPath
public import TerminalDegreeCanonicalRoleCode
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive
open Finset
open scoped Classical
noncomputable section

def pathRoleSeed (ell : ℕ) : Finset (Fin (ell+4)×Fin (ell+4)) :=
  {(⟨0,by omega⟩,⟨2,by omega⟩),(⟨2,by omega⟩,⟨3,by omega⟩),
    (⟨1,by omega⟩,⟨3,by omega⟩)}

def pathRoleRootSet (ell : ℕ) : Finset (Fin (ell+4)) := {⟨0,by omega⟩,⟨1,by omega⟩}

def pathRoleChild (ell : ℕ) (i : Fin ell) : Fin (ell+4) := ⟨i.val+4,by omega⟩

def pathRoleBirthPair (ell : ℕ) (A B : Fin ell→Fin (ell+4)) (i : Fin ell) :
    Finset (Fin (ell+4)×Fin (ell+4)) :=
  {(A i,pathRoleChild ell i),(B i,pathRoleChild ell i)}

def pathRoleEdges (ell : ℕ) (A B : Fin ell→Fin (ell+4)) :=
  pathRoleSeed ell ∪ univ.biUnion (pathRoleBirthPair ell A B)

theorem path_role_edges_card (ell : ℕ) (A B : Fin ell→Fin (ell+4)) (hNe : ∀ i,A i≠B i) :
    (pathRoleEdges ell A B).card=2*ell+3 := by
  have hChild (i : Fin ell) : 4≤(pathRoleChild ell i).val := by simp [pathRoleChild]
  have hDis : Disjoint (pathRoleSeed ell) (univ.biUnion (pathRoleBirthPair ell A B)) := by
    rw [disjoint_left]
    intro e he hE
    obtain ⟨i,_,hi⟩:=mem_biUnion.mp hE
    simp only [pathRoleSeed,mem_insert,mem_singleton] at he
    simp only [pathRoleBirthPair,mem_insert,mem_singleton] at hi
    have h : 4≤e.2.val := by rcases hi with rfl|rfl <;> exact hChild i
    rcases he with rfl|rfl|rfl <;> dsimp at h <;> omega
  have hInject : Function.Injective (pathRoleChild ell) := fun i j he=>Fin.ext (Nat.add_right_cancel
    (congrArg Fin.val he))
  have hB : (univ.biUnion (pathRoleBirthPair ell A B)).card=2*ell := by
    rw [card_biUnion]
    · have hc (i : Fin ell) : (pathRoleBirthPair ell A B i).card=2 := by simp [pathRoleBirthPair,hNe i]
      simp [hc,Nat.mul_comm]
    · intro i _ j _ hij
      simp only [Function.onFun,disjoint_left]
      intro e hi hj
      have hi' : e.2=pathRoleChild ell i := by
        simp [pathRoleBirthPair] at hi
        rcases hi with rfl|rfl <;> rfl
      have hj' : e.2=pathRoleChild ell j := by
        simp [pathRoleBirthPair] at hj
        rcases hj with rfl|rfl <;> rfl
      exact hij (hInject (hi'.symm.trans hj'))
  unfold pathRoleEdges
  rw [card_union_of_disjoint hDis,hB]
  simp [pathRoleSeed,Fin.ext_iff,Prod.mk.injEq]
  omega

theorem path_role_edges_earlier (ell : ℕ) (A B : Fin ell→Fin (ell+4))
    (hA : ∀ i,A i<pathRoleChild ell i) (hB : ∀ i,B i<pathRoleChild ell i) :
    ∀ e∈pathRoleEdges ell A B,e.1<e.2 := by
  intro e he
  rcases mem_union.mp he with hs|hs
  · simp [pathRoleSeed] at hs
    rcases hs with rfl|rfl|rfl <;> simp [Fin.lt_def]
  · obtain ⟨i,_,hi⟩:=mem_biUnion.mp hs
    simp [pathRoleBirthPair] at hi
    rcases hi with rfl|rfl
    · exact hA i
    · exact hB i

theorem path_role_root_mem (ell : ℕ) (v : Fin (ell+4)) :
    v∈pathRoleRootSet ell↔v.val<2 := by
  simp only [pathRoleRootSet,mem_insert,mem_singleton,Fin.ext_iff]
  omega

theorem path_role_root_complement_card (ell : ℕ) :
    (univ \ pathRoleRootSet ell).card=ell+2 := by
  rw [card_sdiff (subset_univ _),card_univ,Fintype.card_fin]
  have hR : (pathRoleRootSet ell).card=2 := by simp [pathRoleRootSet,Fin.ext_iff]
  omega

theorem path_role_no_root_child (ell : ℕ) (A B : Fin ell→Fin (ell+4)) :
    ∀ e∈pathRoleEdges ell A B,e.2∉pathRoleRootSet ell := by
  intro e he
  rw [path_role_root_mem]
  rcases mem_union.mp he with hs|hs
  · simp only [pathRoleSeed,mem_insert,mem_singleton] at hs
    rcases hs with rfl|rfl|rfl <;> dsimp <;> omega
  · obtain ⟨i,_,hi⟩:=mem_biUnion.mp hs
    simp only [pathRoleBirthPair,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl <;> simp [pathRoleChild]

theorem path_role_rows (ell : ℕ) (A B : Fin ell→Fin (ell+4))
    (hAnch : ∀ i,¬((A i).val<2 ∧ (B i).val<2)) :
    let E := pathRoleEdges ell A B
    let R := pathRoleRootSet ell
    (∀ v,#({e∈E | e.2=v})≤2) ∧
    (∀ v,#({e∈E | e.2=v ∧ e.1∈R})≤1) := by
  dsimp only
  let E := pathRoleEdges ell A B
  let R := pathRoleRootSet ell
  have hRoute (v : Fin (ell+4)) :
      (#{e∈E | e.2=v})≤2 ∧ (#{e∈E | e.2=v ∧ e.1∈R})≤1 := by
    by_cases hv : v.val<4
    · have hBase : {e∈E | e.2=v}={e∈pathRoleSeed ell | e.2=v} := by
        ext e
        simp only [mem_filter]
        constructor
        · rintro ⟨he,rfl⟩
          refine ⟨?_,rfl⟩
          rcases mem_union.mp he with he|he
          · exact he
          · obtain ⟨i,_,hi⟩:=mem_biUnion.mp he
            simp only [pathRoleBirthPair,mem_insert,mem_singleton] at hi
            rcases hi with rfl|rfl <;> simp [pathRoleChild] at hv
        · rintro ⟨he,rfl⟩
          exact ⟨mem_union_left _ he,rfl⟩
      have hBaseR : {e∈E | e.2=v ∧ e.1∈R}=
            ({e∈pathRoleSeed ell | e.2=v}).filter (fun e=>e.1∈R) := by
        rw [←hBase,filter_filter]
      rw [hBase,hBaseR]
      have hcases : v.val=0 ∨ v.val=1 ∨ v.val=2 ∨ v.val=3 := by omega
      rcases hcases with h|h|h|h <;>
        simp only [pathRoleSeed,R,filter_insert,path_role_root_mem,Prod.fst,Prod.snd,Fin.ext_iff,filter_singleton] <;>
        norm_num [h] <;> simp [filter_insert,filter_singleton]
    · let i : Fin ell := ⟨v.val-4,by omega⟩
      have hi : pathRoleChild ell i=v := Fin.ext (by simp [pathRoleChild,i]; omega)
      have hR : {e∈E | e.2=v}⊆pathRoleBirthPair ell A B i := by
        intro e he
        obtain ⟨he,hvE⟩:=mem_filter.mp he
        rcases mem_union.mp he with hs|hs
        · simp only [pathRoleSeed,mem_insert,mem_singleton] at hs
          rcases hs with rfl|rfl|rfl <;> have hh := congrArg Fin.val hvE <;> dsimp at hh <;> omega
        · obtain ⟨j,_,hj⟩:=mem_biUnion.mp hs
          have hJ : e.2=pathRoleChild ell j := by
            simp only [pathRoleBirthPair,mem_insert,mem_singleton] at hj
            rcases hj with rfl|rfl <;> rfl
          have heq : i=j := Fin.ext (Nat.add_right_cancel
            (congrArg Fin.val (hi.trans (hvE.symm.trans hJ))))
          exact heq.symm ▸ hj
      refine ⟨(card_le_card hR).trans ((card_insert_le _ _).trans (by simp)),?_⟩
      have hSub : {e∈E | e.2=v ∧ e.1∈R}⊆
          (pathRoleBirthPair ell A B i).filter (fun e=>e.1∈R) := by
        intro e he
        obtain ⟨he,hV,hU⟩:=mem_filter.mp he
        exact mem_filter.mpr ⟨hR (mem_filter.mpr ⟨he,hV⟩),hU⟩
      refine (card_le_card hSub).trans ?_
      have hNN : ¬(A i∈R ∧ B i∈R) := by simpa [R,path_role_root_mem] using hAnch i
      by_cases ha : A i∈R
      · have hb : B i∉R := fun hb=>hNN ⟨ha,hb⟩
        simp [pathRoleBirthPair,filter_insert,filter_singleton,ha,hb]
      · by_cases hb : B i∈R <;> simp [pathRoleBirthPair,filter_insert,filter_singleton,ha,hb]
  exact ⟨fun v=>(hRoute v).1,fun v=>(hRoute v).2⟩

end
end JSP960.TerminalDegreeAdaptive

