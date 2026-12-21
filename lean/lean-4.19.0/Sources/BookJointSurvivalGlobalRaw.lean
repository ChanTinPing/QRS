module

public import BookJointSurvivalPhysicalRawCap
@[expose] public section

/-! The compulsory raw-depth discard may forbid every decreasing
physical offer walk, not just root-started paths. This pays at most a
polynomial factor for the starting offer and also bounds retained shapes. -/

namespace JSP960.BookJointSurvival
open MeasureTheory Set JSP960.PriorityClockLaw
open scoped BigOperators ENNReal

noncomputable def adjNeighborhood {I : Type*} [Fintype I] (adj : I → I → Prop) (x : I) : Finset I := by
  classical
  exact Finset.univ.filter (adj x)

noncomputable def boundedNeighborSlots {I : Type*} [Fintype I]
    (adj : I → I → Prop) {B : ℕ} (_bpos : 0 < B) :
    (I ⊕ I) → Fin B → Option (I × (I ⊕ I)) := by
  classical
  exact fun a i => match a with
    | .inl x => if i.val = 0 then some (x,.inr x) else none
    | .inr x =>
      let S := adjNeighborhood adj x
      if h : i.val < S.card then
        let y := (S.equivFin.symm ⟨i.val,h⟩).val
        some (y,.inr y)
      else none

theorem boundedNeighborSlots_exists {I : Type*} [Fintype I]
    (adj : I → I → Prop) {B : ℕ} (bpos : 0 < B)
    (bound : ∀ a, (adjNeighborhood adj a).card ≤ B)
    (x y : I) (h : adj x y) :
    ∃ i : Fin B, boundedNeighborSlots adj bpos (.inr x) i = some (y,.inr y) := by
  classical
  let S := adjNeighborhood adj x
  have hy : y ∈ S := by simp [S,adjNeighborhood,h]
  let q := S.equivFin ⟨y,hy⟩
  let i := Fin.castLE (bound x) q
  refine ⟨i,?_⟩
  have hQ : i.val < S.card := q.isLt
  change (if hb : i.val < S.card then
    some ((S.equivFin.symm ⟨i.val,hb⟩).val,(Sum.inr (S.equivFin.symm ⟨i.val,hb⟩).val : I ⊕ I)) else none) = _
  rw [dite_eq_left hQ]
  have hq : (⟨i.val,hQ⟩ : Fin S.card) = q := rfl
  rw [hq,Equiv.symm_apply_apply]

theorem encode_adjacency_walk {I : Type*} [Fintype I]
    (adj : I → I → Prop) {B : ℕ} (bpos : 0 < B)
    (bound : ∀ a, (adjNeighborhood adj a).card ≤ B)
    (x : I) (xs : List I) (hChain : (x::xs).IsChain adj) :
    ∃ labels : List (Fin B), labels.length = xs.length ∧
      rawWalk (boundedNeighborSlots adj bpos) (.inr x) labels = some xs := by
  induction xs generalizing x with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons y ys ih =>
    obtain ⟨hxy,hRest⟩ := List.isChain_cons_cons.mp hChain
    obtain ⟨i,hi⟩ := boundedNeighborSlots_exists adj bpos bound x y hxy
    obtain ⟨js,hj,hWalk⟩ := ih y hRest
    exact ⟨i::js,by simp [hj],by simp [rawWalk,hi,hWalk]⟩

theorem raw_adjacency_walk_mass {I : Type*} [Fintype I]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (adj : I → I → Prop) {B : ℕ} (bpos : 0 < B)
    (bound : ∀ a, (adjNeighborhood adj a).card ≤ B)
    (d : ℕ) (hd : 0 < d) :
    PriorityClockLaw.clockMeasure μ {x : I → ℝ | ∃ ls : List I,
      ls.length = d ∧ ls.IsChain adj ∧ ls.Pairwise (fun a b => x b < x a)} ≤
      (((Fintype.card I)*B^d : ℕ) : ℝ≥0∞) * (d.factorial : ℝ≥0∞)⁻¹ := by
  classical
  let E := Fintype.equivFin I
  let roots (i : Fin (Fintype.card I)) : I ⊕ I := .inl (E.symm i)
  let slots := boundedNeighborSlots adj bpos
  refine (measure_mono (t := decreasingWalkEvent roots slots d) ?_).trans
    (static_walk_raw_depth_bound μ roots slots d)
  rintro x ⟨ls,hLen,hAdj,hClock⟩
  cases ls with
  | nil => simp at hLen; omega
  | cons a l =>
    obtain ⟨is,hi,hWalk⟩ := encode_adjacency_walk adj bpos bound a l hAdj
    have hv : slots (roots (E a)) ⟨0,bpos⟩ = some (a,.inr a) := by
      simp [slots,roots,boundedNeighborSlots]
    refine ⟨E a,⟨0,bpos⟩::is,a::l,by simpa [hi] using hLen,?_ ,hClock⟩
    simp [rawWalk,hv,hWalk,slots]

end JSP960.BookJointSurvival
