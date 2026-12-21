module

public import CriticalQueryActualLateReferenceRestriction
public import CriticalQueryActualLateDiscardWholeTape
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {A : Type*} [Fintype A] [DecidableEq A]

def iidMarkOnMask (S : Finset A) (q : ℝ) (hq : 0≤q) (hq1 : q≤1) :
    FiniteLaw (Finset A) :=
  mapLaw (iidExactMarkSet (A:=↥S) q hq hq1)
    (fun z=>z.map (Function.Embedding.subtype (fun a=>a∈S)))

theorem iid_mark_mask_discard_tv (S F : Finset A) (hSF : S⊆F)
    (q : ℝ) (hq : 0≤q) (hq1 : q≤1) :
    halfMassL1 (iidMarkOnMask F q hq hq1) (iidMarkOnMask S q hq hq1)≤
      ((F\S).card:ℝ)*q := by
  let P := iidExactMarkSet (A:=A) q hq hq1
  let g := fun h : Finset A=>h.filter (fun e=>e∈F)
  let f := fun h : Finset A=>h.filter (fun e=>e∈S)
  have hEvent (h : Finset A) (hz : g h≠f h) : ∃ e∈F\S,e∈h := by
    by_contra hN
    apply hz
    ext e
    simp only [g,f,mem_filter]
    constructor
    · rintro ⟨he,hF⟩
      refine ⟨he,?_⟩
      by_contra hS
      exact hN ⟨e,mem_sdiff.mpr ⟨hF,hS⟩,he⟩
    · rintro ⟨he,hS⟩
      exact ⟨he,hSF hS⟩
  unfold iidMarkOnMask
  rw [←iid_mark_set_restriction_exact F,←iid_mark_set_restriction_exact S]
  change halfMassL1 (mapLaw P g) (mapLaw P f)≤_
  apply ((halfMassL1_maps_same_sample P g f).trans (probability_mono P _ _ hEvent)).trans
  apply (probability_finite_witness_union P (F\S) (fun e z=>e∈z)).trans
  have hP (a : A) : probability P (fun z=>a∈z)=q := iid_exact_marker_rate q hq hq1 a
  simp only [hP,sum_const,nsmul_eq_mul,le_refl]

theorem iid_mark_product_discard_tv (S F : ℕ→Finset A) (n : ℕ)
    (hSF : ∀ j<n,S j⊆F j)
    (q : ℝ) (hq : 0≤q) (hq1 : q≤1) :
    halfMassL1 (fixedIndependentMarkProduct (fun j=>iidMarkOnMask (F j) q hq hq1) n)
      (fixedIndependentMarkProduct (fun j=>iidMarkOnMask (S j) q hq hq1) n)≤
      ∑ j∈range n,(((F j)\(S j)).card:ℝ)*q := by
  apply (independent_mark_products_tv_sum _ _ n).trans
  exact sum_le_sum (fun j hj=>iid_mark_mask_discard_tv (S j) (F j) (hSF j (mem_range.mp hj)) q hq hq1)

/-- Number of exact old-endpoint positions removed by the genealogical and
early-depth window, solely in terms of the observable integer calendar. -/
theorem frozen_calendar_discard_positions_total {W : ℕ} (r k cap B depth radius : ℕ)
    (c : ℕ→IntegerAction W) (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (hSupport : 0<(pathLaw (cappedIntegerReference p hp hp1 cap (literalReferenceRemaining r)) [] k).mass
      (chronologicalFixedCounts c k))
    (hWidth : ∀ j≤k,literalLayerWidthGood B (finalHistory j [] (chronologicalFixedCounts c j))) :
    let H := fun j=>finalHistory j [] (chronologicalFixedCounts c j)
    (∑ j∈range k,(lateDiscardedOrdinalPositions r depth radius (H j) (c j)).card)≤
      k*cap*(cap+2)^radius+cap*B*ordinalCountRestarts (H k)*(cap+2)^depth := by
  classical
  let H := fun j=>finalHistory j [] (chronologicalFixedCounts c j)
  let P := cappedIntegerReference (W:=W) p hp hp1 cap (literalReferenceRemaining r)
  have hPos (j : ℕ) (hj : j≤k) : 0<(pathLaw P [] j).mass (chronologicalFixedCounts c j) :=
    chronological_count_prefix_positive P c k j hj hSupport
  have hGood (j : ℕ) (hj : j≤k) : ordinalCountListGood cap (H j) :=
    ordinal_count_list_good_of_script cap j [] (chronologicalFixedCounts c j) True.intro
      (literal_reference_good_full_script r cap p hp hp1 j [] (chronologicalFixedCounts c j) (hPos j hj))
  have hAct (j : ℕ) (hj : j<k) : ordinalCountActionGood (ordinalFromCounts (H j)) cap (c j) := by
    have hN := hGood (j+1) hj
    have hs (j : ℕ) (past : List (IntegerAction W)) (w : Path (IntegerAction W) j) (a : IntegerAction W) :
        finalHistory (j+1) past (snocMarkPath j w a)=a::finalHistory j past w := by
      induction j generalizing past with
      | zero => rfl
      | succ j ih => exact ih (w.1::past) w.2
    change ordinalCountListGood cap (finalHistory (j+1) []
      (snocMarkPath j (chronologicalFixedCounts c j) (c j))) at hN
    rw [hs] at hN
    exact hN.2
  let N := fun j=>(if (c j).isSome ∧ (layerOrdinalFromCounts (H j)).queue.generation<depth
    then cap*B else 0)+cap*(cap+2)^radius
  have hPt (j : ℕ) (hj : j<k) : (lateDiscardedOrdinalPositions r depth radius (H j) (c j)).card≤N j :=
    literal_discarded_mask_card_bound r depth radius cap B (H j) (c j) (hGood j hj.le)
      (ordinal_cap_of_counts_list cap _ (ordinal_good_count_bound_at_all_slots cap _ (hGood j hj.le)))
      (literal_layer_width_flat_bound cap B _ (hGood j hj.le) (hWidth j hj.le)) (hAct j hj)
  change (∑ j∈range k,(lateDiscardedOrdinalPositions r depth radius (H j) (c j)).card)≤_
  apply (sum_le_sum (fun j hj=>hPt j (mem_range.mp hj))).trans
  unfold N
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range]
  have he : (∑ j∈range k,if (c j).isSome ∧
    (layerOrdinalFromCounts (H j)).queue.generation<depth then cap*B else 0)=
    (cap*B)*frozenShallowPopRows depth (H k) := by
    rw [←frozen_count_calendar_shallow_sum c k depth,mul_sum]
    apply sum_congr rfl
    intro j _
    split <;> simp
  rw [he]
  have hg := frozen_shallow_pop_rows_bound cap depth (H k) (hGood k le_rfl)
    (ordinal_cap_of_counts_list cap _ (ordinal_good_count_bound_at_all_slots cap _ (hGood k le_rfl)))
  have hM := Nat.mul_le_mul_left (cap*B) hg
  rw [Nat.mul_assoc (cap*B) (ordinalCountRestarts (H k)) ((cap+2)^depth)] at *
  nlinarith only [hM]

#print axioms iid_mark_product_discard_tv
#print axioms frozen_calendar_discard_positions_total
end
end JSP960.CriticalQuery.FixedSample

