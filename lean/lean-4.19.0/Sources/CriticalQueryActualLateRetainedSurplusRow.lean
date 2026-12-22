module

public import CriticalQueryOrderedRankPhysicalHits
public import CriticalQueryRawMarkPairs
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]

def actualRetainedRowMark (G : SimpleGraph V) [DecidableRel G.Adj] (Y : I→V) (m : ℕ)
    (E : Finset (Fin m×I)) (w : Path (Option V) m) : Finset ↥E := by
  classical
  exact univ.filter (fun i : ↥E=>orderedRankHits m i.val.1 (neighbors G (Y i.val.2)) w)

omit [DecidableEq V] [DecidableEq I] in
theorem actual_retained_row_mark_mem
    (G : SimpleGraph V) [DecidableRel G.Adj] (Y : I→V) (m : ℕ)
    (E : Finset (Fin m×I)) (w : Path (Option V) m) (e : ↥E) :
    e∈actualRetainedRowMark G Y m E w ↔ orderedRankHits m e.val.1 (neighbors G (Y e.val.2)) w := by
  classical
  simp [actualRetainedRowMark]

theorem actual_retained_row_mark_rate
    (G : SimpleGraph V) [DecidableRel G.Adj] (Y : I→V) (m : ℕ) (B : Finset V) (hB : m≤B.card)
    (E : Finset (Fin m×I)) (e : ↥E) :
    trueMarkRate (mapLaw (trueUniformOrderedDraw m B hB) (actualRetainedRowMark G Y m E)) e=
      ((B∩neighbors G (Y e.val.2)).card:ℝ)/B.card := by
  classical
  let : Fintype (Fin m↪↥B) := Fintype.ofFinite _
  rw [trueMarkRate,probability_push_iff]
  have hEv : (fun w=>e∈actualRetainedRowMark G Y m E w)=
      orderedRankHits m e.val.1 (neighbors G (Y e.val.2)) := by
    funext w
    exact propext (actual_retained_row_mark_mem G Y m E w e)
  rw [hEv,physical_ordered_rank_hits_exact]

def actualRetainedRowPairDebt (G : SimpleGraph V) [DecidableRel G.Adj] (Y : I→V) (m : ℕ)
    (B : Finset V) (E : Finset (Fin m×I)) (ef : ↥E×↥E) : ℝ :=
  let i := ef.1.val.1
  let j := ef.2.val.1
  let D := neighbors G (Y ef.1.val.2)
  let H := neighbors G (Y ef.2.val.2)
  if i=j then ((B∩(D∩H)).card:ℝ)/B.card else
    ((B∩D).card:ℝ)*((B∩H).card:ℝ)/((B.card*(B.card-1):ℕ):ℝ)

omit [DecidableEq I] in
theorem actual_retained_row_mark_pair_charge
    (G : SimpleGraph V) [DecidableRel G.Adj] (Y : I→V) (m : ℕ) (B : Finset V) (hB : m≤B.card)
    (E : Finset (Fin m×I)) (ef : ↥E×↥E) :
    probability (trueUniformOrderedDraw m B hB)
      (fun w=>ef.1∈actualRetainedRowMark G Y m E w ∧ ef.2∈actualRetainedRowMark G Y m E w)≤
        actualRetainedRowPairDebt G Y m B E ef := by
  classical
  let : Fintype (Fin m↪↥B) := Fintype.ofFinite _
  let : Fintype (OrderedDistinct ↥B) := by unfold OrderedDistinct; infer_instance
  simp only [actual_retained_row_mark_mem,actualRetainedRowPairDebt]
  by_cases h : ef.1.val.1=ef.2.val.1
  · rw [ite_eq_left h,←h,physical_same_rank_two_hits_exact]
  · rw [ite_eq_right h]
    exact physical_distinct_rank_two_hits_upper _ _ _ m hB _ _ h

theorem actual_retained_row_surplus_mismatch
    (G : SimpleGraph V) [DecidableRel G.Adj] (Y : I→V) (m : ℕ) (B : Finset V) (hB : m≤B.card)
    (E : Finset (Fin m×I)) (r : ↥E→ℝ) (hR : ∀ z,0≤r z) (hTot : (∑ z,r z)≤1) :
    let P := trueUniformOrderedDraw m B hB
    let M := actualRetainedRowMark G Y m E
    let Q := mapLaw (categoricalHazard r hR hTot) singletonMark
    halfMassL1 (mapLaw P M) Q≤
      (∑ z,|((B∩neighbors G (Y z.val.2)).card:ℝ)/B.card-r z|)+
        (3/2)*∑ ef∈(univ : Finset ↥E).offDiag,actualRetainedRowPairDebt G Y m B E ef := by
  classical
  dsimp only
  apply (maximal_mark_step_from_marginals _ r hR hTot).trans
  unfold hazardL1
  simp_rw [actual_retained_row_mark_rate G Y m B hB E]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (mark_multi_debt_ordered_pairs (trueUniformOrderedDraw m B hB) (actualRetainedRowMark G Y m E)).trans
  exact sum_le_sum (fun ef _=>actual_retained_row_mark_pair_charge G Y m B hB E ef)

#print axioms actual_retained_row_surplus_mismatch
end
end JSP960.CriticalQuery.FixedSample
