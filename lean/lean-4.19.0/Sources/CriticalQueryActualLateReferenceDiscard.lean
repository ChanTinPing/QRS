module

public import CriticalQueryActualLateDiscardProbability
public import CriticalQueryActualLateReferenceMarkTapeTV
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {A : Type*} [Fintype A] [DecidableEq A]

theorem reference_iid_row_discard_tv (q : ℝ) (hq : 0≤q) (hq1 : q≤1)
    (S : Finset A) :
    let P := iidExactMarkSet (A:=A) q hq hq1
    halfMassL1 P (mapLaw P (fun h=>h.filter (fun e=>e∈S)))≤
      (((univ : Finset A)\S).card:ℝ)*q := by
  let P := iidExactMarkSet (A:=A) q hq hq1
  let filter := fun h : Finset A=>h.filter (fun e=>e∈S)
  have hEvent (h : Finset A) (hz : h≠filter h) : ∃ e∈(univ : Finset A)\S,e∈h := by
    by_contra hN
    apply hz
    symm
    apply filter_eq_self.mpr
    intro e he
    by_contra hC
    exact hN ⟨e,mem_sdiff.mpr ⟨mem_univ _,hC⟩,he⟩
  have h0 : mapLaw P id=P := by
    apply finite_law_eq_of_path_means
    intro f
    rw [pathMean_mapLaw]
    rfl
  change halfMassL1 P (mapLaw P filter)≤_
  nth_rw 1 [←h0]
  apply ((halfMassL1_maps_same_sample P id filter).trans (probability_mono P _ _ hEvent)).trans
  apply (probability_finite_witness_union P ((univ : Finset A)\S) (fun e z=>e∈z)).trans
  have hP (a : A) : probability P (fun z=>a∈z)=q := iid_exact_marker_rate q hq hq1 a
  simp only [hP,sum_const,nsmul_eq_mul,le_refl]

theorem reference_iid_fixed_tape_mask_cost (q : ℝ) (hq : 0≤q) (hq1 : q≤1)
    (S : ℕ→Finset A) (n : ℕ) :
    let P := iidExactMarkSet (A:=A) q hq hq1
    halfMassL1 (fixedIndependentMarkProduct (fun _=>P) n)
      (fixedIndependentMarkProduct (fun k=>mapLaw P (fun h=>h.filter (fun a=>a∈S k))) n)≤
      ∑ j∈range n,(((univ : Finset A)\S j).card:ℝ)*q := by
  dsimp only
  exact (independent_mark_products_tv_sum _ _ n).trans
    (sum_le_sum (fun j _=>reference_iid_row_discard_tv q hq hq1 (S j)))

#print axioms reference_iid_fixed_tape_mask_cost
end
end JSP960.CriticalQuery.FixedSample

