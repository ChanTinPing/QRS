module

public import TrueFourCycleIndependentOffFreshActualSimpleRoster
public import TrueFourCycleIndependentOffFreshLiteralWalkLists
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical
noncomputable section

/-- Convert a reached list back to the exact finite link alphabet
used in the existing endpoint count. The start is supplied separately. -/
def offThinReachedCode {I : Type*} : (R : List I) → OffFreshWalkCode I R.length
  | [] => PUnit.unit
  | x::R => (x,offThinReachedCode R)

theorem off_thin_reached_code_readback {I : Type*} (R : List I) :
    offFreshTapeReached R.length (offThinReachedCode R)=R := by
  induction R with
  | nil => rfl
  | cons x R ih =>
    change x::offFreshTapeReached R.length (offThinReachedCode R)=x::R
    rw [ih]

/-- Coordinates in the masks of the path-count theorem are precisely
the coordinates of the list that will be split into the original arms. -/
theorem off_thin_tape_getElem {I : Type*} (m : ℕ) :
    ∀ (s : I) (w : OffFreshWalkCode I m) (j : Fin (m+1)),
      offFreshWalkVertex m s w j =
        (s::offFreshTapeReached m w)[j.val]'(by
          rw [List.length_cons,off_fresh_tape_reached_length]
          exact j.isLt) := by
  induction m with
  | zero =>
    intro s w j
    cases j using Fin.cases
    · rfl
    · rename_i j
      exact Fin.elim0 j
  | succ m ih =>
    intro s w j
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact ih w.1 w.2 j

theorem off_thin_reached_code_closed_iff {I : Type*} (A : I→I→Prop) (s t : I) (R : List I) :
    offFreshWalkClosedOK A R.length s (offThinReachedCode R) t ↔
      (s::R).IsChain A ∧ R.getLast?.getD s=t := by
  induction R generalizing s with
  | nil => simp [offThinReachedCode,offFreshWalkClosedOK]
  | cons v R ih =>
    change (_ ∧ offFreshWalkClosedOK A R.length v (offThinReachedCode R) t) ↔ _
    have hLast : (v::R).getLast?.getD s=R.getLast?.getD v := by
      cases R <;> simp [List.getLast?]
    rw [ih,hLast,List.isChain_cons_cons]
    tauto

/-- The physical endpoint-conditioned count is equivalent to
adjacency, no forbidden interior label, and no repeated labels
other than the permitted prescribed end closure. -/
theorem off_thin_simple_endpoint_iff_list {I : Type*} [Fintype I]
    (A : I→I→Prop) (s t : I) (F : Finset I) (R : List I) :
    let U := s::R
    offThinReachedCode R∈offFreshSimpleEndpointRoster A R.length s t F ↔
      U.IsChain A ∧ R.getLast?.getD s=t ∧
      (∀ (i j : ℕ) (hi : i<U.length) (hj : j<U.length), i<j →
        ¬(i=0 ∧ j=R.length) → U[i]≠U[j]) ∧
      (∀ (j : ℕ) (hj : j<U.length), 0<j → j<R.length → U[j]∉F) := by
  intro U
  have hLen : U.length=R.length+1 := rfl
  have hVertex (j : Fin (R.length+1)) :
      offFreshWalkVertex R.length s (offThinReachedCode R) j =
        U[j.val]'(by rw [hLen]; exact j.isLt) := by
    simpa only [off_thin_reached_code_readback,U] using
      off_thin_tape_getElem R.length s (offThinReachedCode R) j
  unfold offFreshSimpleEndpointRoster offFreshWalkClosedRoster
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,off_thin_reached_code_closed_iff]
  constructor
  · rintro ⟨⟨hLink,hEnd⟩,hRepeat,hBan⟩
    refine ⟨hLink,hEnd,?_,?_⟩
    · intro i j hi hj hlt hNo
      let i' : Fin (R.length+1) := ⟨i,by rwa [hLen] at hi⟩
      let j' : Fin (R.length+1) := ⟨j,by rwa [hLen] at hj⟩
      have hmem : (i',j')∈offFreshRepeatTags R.length :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt,hNo⟩
      have hh := hRepeat (i',j') hmem
      rw [hVertex,hVertex] at hh
      exact hh.symm
    · intro j hj hpos hlt
      let j' : Fin (R.length+1) := ⟨j,by rwa [hLen] at hj⟩
      have hh := hBan j' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpos,hlt⟩)
      simpa only [hVertex] using hh
  · rintro ⟨hLink,hEnd,hRepeat,hBan⟩
    refine ⟨⟨hLink,hEnd⟩,?_,?_⟩
    · intro ij hij
      obtain ⟨_,hlt,hNo⟩ := Finset.mem_filter.mp hij
      rw [hVertex,hVertex]
      exact (hRepeat _ _ _ _ hlt hNo).symm
    · intro j hj
      obtain ⟨_,hpos,hlt⟩ := Finset.mem_filter.mp hj
      rw [hVertex]
      exact hBan _ _ hpos hlt

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
