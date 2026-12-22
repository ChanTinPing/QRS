module

public import CriticalQueryActualLateMarkProductTV
public import CriticalQueryActualLateMaskedReferenceTV
@[expose] public section

namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample Poissonization
noncomputable section
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]

omit [Fintype A] [Fintype B] [DecidableEq B] in
theorem map_path_snoc_mark {Y Z : Type*} (f : Y→Z)
    (n : ℕ) (z : Path Y n) (a : Y) :
    mapPath f (n+1) (snocMarkPath n z a)=snocMarkPath n (mapPath f n z) (f a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (f z.1,mapPath f (n+1) (snocMarkPath n z.2 a))=
      (f z.1,snocMarkPath n (mapPath f n z.2) (f a))
    rw [ih]

omit [DecidableEq B] in
theorem independent_mark_products_tv_sum [DecidableEq A]
    (P Q : ℕ→FiniteLaw A) (n : ℕ) :
    halfMassL1 (fixedIndependentMarkProduct P n) (fixedIndependentMarkProduct Q n)≤
      ∑ k∈range n,halfMassL1 (P k) (Q k) := by
  apply late_full_mark_tv_of_local_prefix_budgets _ _ _ rfl
  intro k _
  change halfMassL1 (mapLaw (join (fixedIndependentMarkProduct P k) (fun _=>P k))
      (fun z=>snocMarkPath k z.1 z.2))
    (mapLaw (join (fixedIndependentMarkProduct P k) (fun _=>Q k))
      (fun z=>snocMarkPath k z.1 z.2))≤_
  apply (halfMassL1_mapLaw_contraction _ _ _).trans
  apply (halfMassL1_join _ _ _ _).trans
  have hzero : halfMassL1 (fixedIndependentMarkProduct P k) (fixedIndependentMarkProduct P k)=0 := by
    simp [halfMassL1]
  simp only [pathMean,hzero,zero_add,←sum_mul,FiniteLaw.total,one_mul,le_refl]

theorem independent_marker_product_push [DecidableEq A] (P : ℕ→FiniteLaw A)
    (f : A→B) (n : ℕ) :
    mapLaw (fixedIndependentMarkProduct P n) (mapPath f n)=
      fixedIndependentMarkProduct (fun k=>mapLaw (P k) f) n := by
  induction n with
  | zero =>
    apply finite_law_eq_of_path_means
    intro g
    change pathMean (mapLaw (nilLaw : FiniteLaw (Path A 0)) (mapPath f 0)) g=_
    erw [pathMean_mapLaw]
    rfl
  | succ n ih =>
    change mapLaw (mapLaw (join (fixedIndependentMarkProduct P n) (fun _=>P n))
      (fun z=>snocMarkPath n z.1 z.2)) (mapPath f (n+1))=
      mapLaw (join (fixedIndependentMarkProduct (fun k=>mapLaw (P k) f) n)
        (fun _=>mapLaw (P n) f)) (fun z=>snocMarkPath n z.1 z.2)
    rw [map_comp_law,←ih]
    apply finite_law_eq_of_path_means
    intro g
    rw [pathMean_mapLaw,pathMean_mapLaw,pathMean_join_exact,pathMean_join_exact]
    change pathMean (fixedIndependentMarkProduct P n)
      (fun w=>pathMean (P n) (fun a=>g (mapPath f (n+1) (snocMarkPath n w a)))) =
      pathMean (mapLaw (fixedIndependentMarkProduct P n) (mapPath f n))
        (fun w=>pathMean (mapLaw (P n) f) (fun a=>g (snocMarkPath n w a)))
    rw [pathMean_mapLaw]
    unfold pathMean
    apply sum_congr rfl
    intro w _
    congr 1
    change pathMean (P n) (fun a=>g (mapPath f (n+1) (snocMarkPath n w a)))=
      pathMean (mapLaw (P n) f) (fun a=>g (snocMarkPath n (mapPath f n w) a))
    rw [pathMean_mapLaw]
    simp_rw [map_path_snoc_mark]
    rfl

omit [Fintype B] [DecidableEq B] in
theorem masked_reference_tape_to_categorical [DecidableEq A]
    (S : ℕ→Finset A) (q : ℝ) (hq : 0≤q) (hq1 : q≤1)
    (hs : ∀ k,(∑ _i : ↥(S k),q)≤1) (n : ℕ) :
    let P := fun k=>mapLaw (iidExactMarkSet (A:=↥(S k)) q hq hq1)
      (fun z=>z.map (Function.Embedding.subtype (fun a=>a∈S k)))
    let Q := fun k=>categoricalHazard (maskedOrdinalRates (S k) (fun _=>q))
      (masked_ordinal_rate_nonneg (S k) (fun _=>q) (fun _=>hq))
      ((sum_masked_ordinal_rates (S k) (fun _=>q)).trans_le (hs k))
    halfMassL1 (fixedIndependentMarkProduct P n)
      (mapLaw (fixedIndependentMarkProduct Q n) (mapPath singletonMark n))≤
      ∑ k∈range n,(3/2)*(((S k).card:ℝ)*q)^2 := by
  dsimp only
  rw [independent_marker_product_push]
  apply (independent_mark_products_tv_sum _ _ n).trans
  exact sum_le_sum (fun k _=>masked_reference_exact_mark_step_tv (S k) q hq hq1 (hs k))

#print axioms masked_reference_tape_to_categorical
end
end JSP960.CriticalQuery.Predictable

