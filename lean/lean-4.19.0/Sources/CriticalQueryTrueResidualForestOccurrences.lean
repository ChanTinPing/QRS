module

public import CriticalQueryTrueResidualForestHostCount
public import Mathlib.Algebra.BigOperators.Fin
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section

def ForestShape.childList : ForestShape → List ForestShape
  | .nil => []
  | .cons c s => c :: s.childList

def ForestShape.maxWidth : ForestShape → ℕ
  | .nil => 0
  | .cons c s => max (ForestShape.width (.cons c s)) (max c.maxWidth s.maxWidth)

theorem ForestShape.childList_length (t : ForestShape) : t.childList.length=t.width := by
  induction t with
  | nil => rfl
  | cons c s hc hs => simp [ForestShape.childList,ForestShape.width,hs]

theorem ForestShape.width_le_max (t : ForestShape) : t.width≤t.maxWidth := by
  cases t with
  | nil => simp [ForestShape.width,ForestShape.maxWidth]
  | cons c s => exact le_max_left _ _

theorem ForestShape.child_lt_mass {t c : ForestShape} (hc : c ∈ t.childList) : c.mass<t.mass := by
  induction t with
  | nil => simp [ForestShape.childList] at hc
  | cons a s ha hs =>
    rw [ForestShape.childList,List.mem_cons] at hc
    cases hc with
    | inl h => rw [h,ForestShape.mass]; omega
    | inr h => have hh := hs h; rw [ForestShape.mass]; omega

theorem ForestShape.child_le_max {t c : ForestShape} (hc : c ∈ t.childList) : c.maxWidth≤t.maxWidth := by
  induction t with
  | nil => simp [ForestShape.childList] at hc
  | cons a s ha hs =>
    rw [ForestShape.childList,List.mem_cons] at hc
    cases hc with
    | inl h =>
      rw [h,ForestShape.maxWidth]
      exact (le_max_left a.maxWidth s.maxWidth).trans (le_max_right _ _)
    | inr h =>
      rw [ForestShape.maxWidth]
      exact (hs h).trans ((le_max_right a.maxWidth s.maxWidth).trans (le_max_right _ _))

/-- Identical child shapes at distinct positions remain distinct occurrences. -/
abbrev ForestOccurrence (b : ℕ) := {t : ForestShape // t.maxWidth≤b} × ℕ

def forestOccurrenceGet (b : ℕ) (v : ForestOccurrence b) :
    Fin v.1.val.childList.length ↪ ForestOccurrence b :=
  ⟨fun i=> (⟨v.1.val.childList[i.1],
    (ForestShape.child_le_max (List.getElem_mem i.2)).trans v.1.property⟩, i.1),
    fun a c he=>Fin.ext (congrArg Prod.snd he)⟩

def forestOccurrenceChildren (b : ℕ) (v : ForestOccurrence b) : Finset (ForestOccurrence b) :=
  univ.map (forestOccurrenceGet b v)

theorem forestOccurrence_children_height (b : ℕ) (v u : ForestOccurrence b)
    (hu : u ∈ forestOccurrenceChildren b v) : u.1.val.mass<v.1.val.mass := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hu
  exact ForestShape.child_lt_mass (List.getElem_mem i.2)

theorem forestOccurrence_children_card (b : ℕ) (v : ForestOccurrence b) :
    (forestOccurrenceChildren b v).card≤b := by
  simp only [forestOccurrenceChildren,card_map,Fintype.card_fin,card_univ,ForestShape.childList_length]
  exact v.1.val.width_le_max.trans v.1.property

theorem forestOccurrence_children_prod {M : Type*} [CommMonoid M]
    (b : ℕ) (v : ForestOccurrence b) (f : ForestShape → M) :
    (∏ u ∈ forestOccurrenceChildren b v,f u.1.val) = (v.1.val.childList.map f).prod := by
  rw [forestOccurrenceChildren,prod_map]
  exact Fin.prod_univ_fun_getElem v.1.val.childList f

end
end JSP960.CriticalQuery.FixedSample
