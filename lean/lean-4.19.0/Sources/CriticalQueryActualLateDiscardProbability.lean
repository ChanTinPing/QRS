module

public import CriticalQueryActualLateMaskNesting
public import CriticalQueryActualLateLiteralRowGeometry
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem probability_finite_witness_union {I X : Type*} [Fintype X] [DecidableEq I]
    (P : FiniteLaw X) (S : Finset I) (e : I→X→Prop) :
    probability P (fun x=>∃ i∈S,e i x)≤∑ i∈S,probability P (e i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [probability]
  | @insert i S hI ih =>
    rw [sum_insert hI]
    have he : (fun x=>∃ j∈insert i S,e j x)=(fun x=>e i x ∨ ∃ j∈S,e j x) := by
      funext x
      apply propext
      simp only [mem_insert]
      constructor
      · rintro ⟨j,rfl|hj,he⟩
        · exact Or.inl he
        · exact Or.inr ⟨j,hj,he⟩
      · rintro (h|⟨j,hj,h⟩)
        · exact ⟨i,Or.inl rfl,h⟩
        · exact ⟨j,Or.inr hj,h⟩
    rw [he]
    exact (probability_union_le P _ _).trans (add_le_add_right ih _)

theorem literal_full_birth_marker_probability_bound
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V) (D : ℝ) (hD : 0<D)
    (h : List (IntegerAction W×OrderedArrival W V)) (x : V) (xs : List V)
    (hNow : (orderedFineCursor G T W h).state.queue.current=x::xs)
    (hRoom : D/4≤((hostHits G x (orderedFineCursor G T W h).state.unseen).card:ℝ))
    (m : Fin (W+3)) (hm : m.val≤(hostHits G x (orderedFineCursor G T W h).state.unseen).card)
    (e : Fin (W+3)×Fin Wh.r) (he : e∈lateOrdinalSurplusMask Wh.r 0 0 (h.map Prod.fst) (some m))
    (hDiff : x≠(chronologicalOrderedBirths h).getD e.2.val d) :
    let S := orderedFineCursor G T W h
    let P := orderedCursorUpdate G W (canonicalArrival S) (some m)
    probability P (fun z=>e∈actualLateMaskMarkSet G W Wh.r 0 0 d h (some m) z)≤4*(Wh.B:ℝ)/D := by
  classical
  let S := orderedFineCursor G T W h
  let B := hostHits G x S.state.unseen
  let y := (chronologicalOrderedBirths h).getD e.2.val d
  let i : Fin m.val := ⟨e.1.val,(literal_surplus_mask_positional Wh.r 0 0 (h.map Prod.fst) m e he).1⟩
  let P := trueUniformOrderedDraw m.val B hm
  let : Fintype (Fin m.val↪↥B) := Fintype.ofFinite _
  have hArrival : canonicalArrival S=.pop x S.state.unseen S.quota S.valid := by unfold canonicalArrival; rw [hNow]
  change probability (orderedCursorUpdate G W (canonicalArrival S) (some m)) _≤_
  rw [hArrival]
  change probability (if hy : m.val≤B.card then physicalOrderedChildFiber B m hy else dummy none) _≤_
  rw [dite_eq_left hm]
  change probability (mapLaw P (orderedChildPayload m)) _≤_
  rw [probability_push_iff]
  have hEv : (fun w=>e∈actualLateMaskMarkSet G W Wh.r 0 0 d h (some m) (orderedChildPayload m w))=
      orderedRankHits m.val i (neighbors G y) := by
    funext w
    apply propext
    rw [actual_literal_row_marker_iff]
    simp only [he,true_and]
    constructor
    · rintro ⟨hi,h⟩
      exact h
    · intro h
      exact ⟨i.isLt,h⟩
  rw [hEv,physical_ordered_rank_hits_exact]
  have hB : ((B∩neighbors G y).card:ℝ)≤(Wh.B:ℝ) := by
    have hSub : B∩neighbors G y⊆hostHits G x (neighbors G y) := by
      intro v hv
      simp only [B,hostHits,mem_inter,mem_filter] at hv ⊢
      exact ⟨hv.2,hv.1.2⟩
    have hCode := Wh.codegrees x y hDiff
    unfold codegreeOff at hCode
    rw [ite_eq_right hDiff] at hCode
    exact (Nat.cast_le.mpr (card_le_card hSub)).trans hCode
  have hmP : 0<(B.card:ℝ) := by linarith
  apply (div_le_div_of_nonneg_right hB hmP.le).trans
  rw [div_le_div_iff₀ hmP hD]
  have hW : (Wh.B:ℝ)* (D/4)≤(Wh.B:ℝ)*B.card := mul_le_mul_of_nonneg_left hRoom (by positivity)
  nlinarith only [hW]

theorem literal_one_row_discard_probability
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W depth radius : ℕ) (d : V) (D : ℝ) (hD : 0<D)
    (h : List (IntegerAction W×OrderedArrival W V)) (x : V) (xs : List V)
    (hNow : (orderedFineCursor G T W h).state.queue.current=x::xs)
    (hRoom : D/4≤((hostHits G x (orderedFineCursor G T W h).state.unseen).card:ℝ))
    (m : Fin (W+3)) (hm : m.val≤(hostHits G x (orderedFineCursor G T W h).state.unseen).card)
    (hDiff : ∀ e∈lateOrdinalSurplusMask Wh.r 0 0 (h.map Prod.fst) (some m),
      x≠(chronologicalOrderedBirths h).getD e.2.val d) :
    let S := orderedFineCursor G T W h
    let P := orderedCursorUpdate G W (canonicalArrival S) (some m)
    probability P (fun z=>actualLateMaskMarkSet G W Wh.r 0 0 d h (some m) z≠
      actualLateMaskMarkSet G W Wh.r depth radius d h (some m) z) ≤
      ((lateDiscardedOrdinalPositions Wh.r depth radius (h.map Prod.fst) (some m)).card:ℝ)* (4*(Wh.B:ℝ)/D) := by
  classical
  let S := orderedFineCursor G T W h
  let P := orderedCursorUpdate G W (canonicalArrival S) (some m)
  let Ω := lateDiscardedOrdinalPositions Wh.r depth radius (h.map Prod.fst) (some m)
  let full := actualLateMaskMarkSet G W Wh.r 0 0 d h (some m)
  let mask := actualLateMaskMarkSet G W Wh.r depth radius d h (some m)
  have hW (z) (hz : full z≠mask z) : ∃ e∈Ω,e∈full z := by
    by_contra hN
    apply hz
    symm
    unfold mask
    rw [actual_literal_row_mask_is_filter]
    apply filter_eq_self.mpr
    intro e he
    have hFull:=literal_physical_marks_stay_in_count_mask G W Wh.r 0 0 d h (some m) z he
    by_contra hC
    exact hN ⟨e,mem_sdiff.mpr ⟨hFull,hC⟩,he⟩
  apply ((probability_mono P _ _ hW).trans
    (probability_finite_witness_union P Ω (fun e z=>e∈full z))).trans
  calc
    _≤∑ _e∈Ω,4*(Wh.B:ℝ)/D := by
      apply sum_le_sum
      intro e he
      have hE := (mem_sdiff.mp he).1
      exact literal_full_birth_marker_probability_bound G Wh T W d D hD h x xs hNow hRoom m hm e hE (hDiff e hE)
    _=_ := by simp only [sum_const,nsmul_eq_mul]; rfl

#print axioms literal_one_row_discard_probability
end
end JSP960.CriticalQuery.FixedSample

