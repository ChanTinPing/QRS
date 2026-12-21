module

public import BookJointSurvivalShapes
public import BookJointSurvivalForest
@[expose] public section

/-! A finite forest obeying the resource time order has an actual plane
encoding. Existence is by deleting a deepest leaf and reinserting it,
so no interleaving order of disjoint physical ancestry branches is paid. -/

namespace JSP960.BookJointSurvival
universe u

inductive LabelledPlane (α : Type*)
  | nil
  | cons (label : α) (children siblings : LabelledPlane α)

def LabelledPlane.shape {α : Type u} : LabelledPlane α → PlaneForest
  | .nil => .nil
  | .cons _ c s => .cons c.shape s.shape

def LabelledPlane.preorder {α : Type u} : LabelledPlane α → List α
  | .nil => []
  | .cons x c s => x :: (c.preorder ++ s.preorder)

def LabelledPlane.entries {α : Type u} (p : Option α) : LabelledPlane α → List (α × Option α)
  | .nil => []
  | .cons x c s => (x,p) :: (c.entries (some x) ++ s.entries p)

theorem LabelledPlane.entries_map_fst {α : Type u} (F : LabelledPlane α) (p : Option α) :
    (F.entries p).map Prod.fst = F.preorder := by
  induction F generalizing p with
  | nil => rfl
  | cons x c s ihc ihs => simp [LabelledPlane.entries,LabelledPlane.preorder,ihc,ihs]

theorem LabelledPlane.preorder_length {α : Type u} (F : LabelledPlane α) :
    F.preorder.length = F.shape.size := by
  induction F with
  | nil => rfl
  | cons x c s ihc ihs =>
    simp only [LabelledPlane.preorder,LabelledPlane.shape,PlaneForest.size,
      List.length_cons,List.length_append,ihc,ihs]
 
noncomputable def LabelledPlane.insertChild {α : Type u} [DecidableEq α] (target fresh : α) :
    LabelledPlane α → LabelledPlane α
  | .nil => .nil
  | .cons x c s =>
    if target = x then .cons x (.cons fresh .nil c) s
    else if target ∈ c.preorder then .cons x (c.insertChild target fresh) s
    else .cons x c (s.insertChild target fresh)

theorem LabelledPlane.insertChild_entries {α : Type u} [DecidableEq α] (F : LabelledPlane α)
    (p : Option α) (target fresh : α) (hTarget : target ∈ F.preorder) :
    (F.insertChild target fresh |>.entries p).Perm ((fresh,some target) :: F.entries p) := by
  induction F generalizing p with
  | nil => simp [LabelledPlane.preorder] at hTarget
  | cons x c s hc hs =>
    by_cases hx : target = x
    · subst x
      simp only [LabelledPlane.insertChild,LabelledPlane.entries]

      exact List.Perm.swap _ _ _
    · by_cases hm : target ∈ c.preorder
      · simp only [LabelledPlane.insertChild,ite_eq_right hx,ite_eq_left hm,LabelledPlane.entries]
        have hA := (hc (some x) hm).append_right (s.entries p)
        simp only [List.cons_append] at hA
        exact (hA.cons (x,p)).trans (List.Perm.swap _ _ _)
      · have hS : target ∈ s.preorder := by
          simpa [LabelledPlane.preorder,hx,hm] using hTarget
        simp only [LabelledPlane.insertChild,ite_eq_right hx,ite_eq_right hm,LabelledPlane.entries]
        have hA := (hs p hS).append_left (c.entries (some x))
        exact (hA.cons (x,p)).trans
          (((List.perm_middle).cons (x,p)).trans (List.Perm.swap _ _ _))

theorem labelled_plane_realizes_forest {α : Type u} (T : ResourceForest α) :
    ∃ F : LabelledPlane α, F.preorder.Nodup ∧
      ∀ x p, (x,p) ∈ F.entries none ↔ x ∈ T.nodes ∧ T.parent x = p := by
  classical
  have go (S : Finset α) (hClose : ∀ x ∈ S, ∀ y, T.parent x = some y → y ∈ S)
      (hSub : S ⊆ T.nodes) :
      ∃ F : LabelledPlane α, F.preorder.Nodup ∧
        ∀ x p, (x,p) ∈ F.entries none ↔ x ∈ S ∧ T.parent x = p := by
    induction S using Finset.strongInduction with
    | H S ih =>
      by_cases hEmpty : S = ∅
      · subst S
        exact ⟨.nil,by simp [LabelledPlane.preorder],by simp [LabelledPlane.entries]⟩
      obtain ⟨z,hz,hMax⟩ := Finset.exists_max_image S T.depth (Finset.ne_empty_iff_nonempty.mp hEmpty)
      let Q := S.erase z
      have hCloseQ : ∀ x ∈ Q, ∀ y, T.parent x = some y → y ∈ Q := by
        intro x hx y hP
        obtain ⟨hne,hxS⟩ := Finset.mem_erase.mp hx
        apply Finset.mem_erase.mpr
        refine ⟨?_,hClose x hxS y hP⟩
        intro he
        have hLt := T.depth_strict x (hSub hxS) y hP
        rw [he] at hLt
        exact (not_lt_of_ge (hMax x hxS)) hLt
      have hQ : Q ⊂ S := Finset.erase_ssubset hz
      obtain ⟨F,hF,hMem⟩ := ih Q hQ hCloseQ ((Finset.erase_subset _ _).trans hSub)
      have hzF : z ∉ F.preorder := by
        intro hh
        rw [← F.entries_map_fst none] at hh
        obtain ⟨⟨v,p⟩,hm,he⟩ := List.mem_map.mp hh
        change v = z at he
        subst v
        exact (Finset.mem_erase.mp ((hMem z p).mp hm).1).1 rfl
      suffices hNew : ∃ G : LabelledPlane α,
          (G.entries none).Perm ((z,T.parent z) :: F.entries none) by
        obtain ⟨G,hG⟩ := hNew
        refine ⟨G,?_ ,?_⟩
        · have hMap := hG.map Prod.fst
          simp only [G.entries_map_fst none,List.map_cons,F.entries_map_fst none] at hMap
          exact hMap.nodup_iff.mpr (List.nodup_cons.mpr ⟨hzF,hF⟩)
        · intro x p
          rw [hG.mem_iff,List.mem_cons,hMem x p]
          constructor
          · rintro (he | ⟨hx,hP⟩)
            · obtain ⟨rfl,hEq⟩ := Prod.mk.inj he
              exact ⟨hz,hEq.symm⟩
            · exact ⟨(Finset.mem_erase.mp hx).2,hP⟩
          · rintro ⟨hx,hP⟩
            by_cases he : x = z
            · exact Or.inl (Prod.ext he (by exact hP.symm.trans (congrArg T.parent he)))
            · exact Or.inr ⟨Finset.mem_erase.mpr ⟨he,hx⟩,hP⟩
      cases hP : T.parent z with
      | none =>
        exact ⟨.cons z .nil F,by simp [LabelledPlane.entries]⟩
      | some a =>
        have haS := hClose z hz a hP
        have ha : a ∈ Q := Finset.mem_erase.mpr ⟨
          (fun he => by simpa [he] using T.depth_strict z (hSub hz) a hP),haS⟩
        have haF : a ∈ F.preorder := by
          rw [← F.entries_map_fst none]
          exact List.mem_map_of_mem ((hMem a (T.parent a)).mpr ⟨ha,rfl⟩)
        exact ⟨F.insertChild a z,F.insertChild_entries none a z haF⟩
  exact go T.nodes T.closed (fun _ h => h)

theorem labelled_plane_exact_size {α : Type u} (T : ResourceForest α) :
    ∃ F : LabelledPlane α, F.preorder.Nodup ∧ F.shape.size = T.nodes.card ∧
      ∀ x p, (x,p) ∈ F.entries none ↔ x ∈ T.nodes ∧ T.parent x = p := by
  classical
  obtain ⟨F,hN,hP⟩ := labelled_plane_realizes_forest T
  have hFin : F.preorder.toFinset = T.nodes := by
    ext x
    rw [List.mem_toFinset,← F.entries_map_fst none,List.mem_map]
    constructor
    · rintro ⟨⟨a,p⟩,h,he⟩
      change a = x at he
      subst a
      exact ((hP x p).mp h).1
    · intro h
      exact ⟨(x,T.parent x),(hP x (T.parent x)).mpr ⟨h,rfl⟩,rfl⟩
  have hc := congrArg Finset.card hFin
  rw [List.toFinset_card_of_nodup hN,F.preorder_length] at hc
  exact ⟨F,hN,hc,hP⟩

end JSP960.BookJointSurvival
