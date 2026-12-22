module

public import CriticalQueryActualLateMaskPhysicalLaw
public import CriticalQueryActualLateMultiPhysicalBill
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V A B : Type*} [Fintype V] [DecidableEq V] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

omit [Fintype V] [DecidableEq V] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem mark_multi_weight_path_mean {X : Type*} [Fintype X] (Q : FiniteLaw (Finset X)) :
    markMultiWeight Q=pathMean Q (fun H=>if 2≤H.card then (H.card:ℝ) else 0) := by
  classical
  unfold markMultiWeight pathMean
  apply sum_congr rfl
  intro x _
  by_cases h : 2≤x.card <;> simp [h]

omit [Fintype V] [DecidableEq V] [DecidableEq A] in
theorem mark_multi_weight_embedding_exact (P : FiniteLaw (Finset A)) (e : A↪B) :
    markMultiWeight (mapLaw P (fun s=>s.map e))=markMultiWeight P := by
  rw [mark_multi_weight_path_mean,mark_multi_weight_path_mean,pathMean_mapLaw]
  unfold pathMean
  apply sum_congr rfl
  intro x _
  simp [Function.comp_apply]

theorem literal_actual_mask_one_row_multimark_bill
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W depth radius : ℕ) (d : V) (D : ℝ) (hD : 8≤D)
    (h : List (IntegerAction W×OrderedArrival W V)) (x : V) (xs : List V)
    (hNow : (orderedFineCursor G T W h).state.queue.current=x::xs)
    (hRoom : D/4≤((hostHits G x (orderedFineCursor G T W h).state.unseen).card:ℝ))
    (m : Fin (W+3)) (hm : m.val≤(hostHits G x (orderedFineCursor G T W h).state.unseen).card)
    (hDiff : ∀ z : ↥(lateLocalRetainedMask Wh.r depth radius (h.map Prod.fst) m),
      x≠(chronologicalOrderedBirths h).getD z.val.2.val d) :
    let S := orderedFineCursor G T W h
    let P := orderedCursorUpdate G W (canonicalArrival S) (some m)
    let E := lateLocalRetainedMask Wh.r depth radius (h.map Prod.fst) m
    let Y := fun i : Fin Wh.r=>(chronologicalOrderedBirths h).getD i.val d
    markMultiWeight (mapLaw P (actualLateMaskMarkSet G W Wh.r depth radius d h (some m)))≤
        ∑ e∈(univ : Finset ↥E).offDiag,
          if e.1.val.1=e.2.val.1 then
            (4/D)*(tripleCodegree G x (Y e.1.val.2) (Y e.2.val.2):ℝ)
          else 32*(Wh.B:ℝ)^2/D^2 := by
  classical
  let S := orderedFineCursor G T W h
  let B := hostHits G x S.state.unseen
  let E := lateLocalRetainedMask Wh.r depth radius (h.map Prod.fst) m
  let Y := fun i : Fin Wh.r=>(chronologicalOrderedBirths h).getD i.val d
  let code := lateLocalMaskCode m E
  let P := trueUniformOrderedDraw m.val B hm
  let F := actualRetainedRowMark G Y m.val E
  let R := physicalOrdinalSurplusReadout G Y m E code
  have hArrival : canonicalArrival S=.pop x S.state.unseen S.quota S.valid := by unfold canonicalArrival; rw [hNow]
  change markMultiWeight (mapLaw (orderedCursorUpdate G W (canonicalArrival S) (some m)) R)≤_
  rw [hArrival]
  change markMultiWeight (mapLaw (if hy : m.val≤B.card then physicalOrderedChildFiber B m hy else dummy none) R)≤_
  rw [dite_eq_left hm]
  change markMultiWeight (mapLaw (mapLaw P (orderedChildPayload m)) R)≤_
  rw [map_comp_law]
  have he : R ∘ orderedChildPayload m=(fun s : Finset ↥E=>s.map code) ∘ F := by
    funext z
    exact physical_ordinal_surplus_readout_on_birth G Y m E code z
  rw [he,←map_comp_law,mark_multi_weight_embedding_exact]
  exact actual_late_surplus_row_multi_bill G Wh T W D hD h x hRoom m.val hm E Y hDiff

#print axioms literal_actual_mask_one_row_multimark_bill
end
end JSP960.CriticalQuery.FixedSample

