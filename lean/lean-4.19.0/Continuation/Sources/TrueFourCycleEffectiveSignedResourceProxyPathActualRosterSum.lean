module

public import TrueFourCycleNativeOwnedCoreRoster
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped Classical BigOperators
noncomputable section

private def effectiveProxyOwnedIndex : OwnedMarkedCore→Sum (ℕ×ℕ) ℕ
  | .cone v L _=>Sum.inl (L,v)
  | .tetra z=>Sum.inr z

private def effectiveProxyOwnedWord : OwnedMarkedCore→List ℕ
  | .cone _ _ xs=>List.ofFn xs
  | .tetra _=>[]

/-- Exact disjoint enumeration of the actual finite effective roster.
No orientation is quotient out, and the tetra contribution is a
separate summand, not assigned to any length-three cone. -/
theorem effective_proxy_actual_roster_sum (N q : ℕ) (f : OwnedMarkedCore→ℝ) :
    (∑ C∈nativeOwnedCoreRoster N q,f C) =
      (∑ L∈range (2*q+1),∑ v∈range N,∑ xs∈nativeBoundedConeWords N L,
        f (.cone v L xs)) + ∑ z∈range N,f (.tetra z) := by
  classical
  let S (L v : ℕ) := (nativeBoundedConeWords N L).image (fun xs=>OwnedMarkedCore.cone v L xs)
  let A (L : ℕ) := (range N).biUnion (S L)
  let B := (range N).image OwnedMarkedCore.tetra
  have hS (L v : ℕ) {C : OwnedMarkedCore} (h : C∈S L v) :
      effectiveProxyOwnedIndex C=.inl (L,v) := by
    obtain ⟨x,_,rfl⟩:=mem_image.mp h
    rfl
  have hA (L : ℕ) {C : OwnedMarkedCore} (h : C∈A L) :
      ∃ v,effectiveProxyOwnedIndex C=.inl (L,v) := by
    obtain ⟨v,_,hv⟩:=mem_biUnion.mp h
    exact ⟨v,hS L v hv⟩
  have hAB : Disjoint ((range (2*q+1)).biUnion A) B := by
    rw [disjoint_left]
    intro C hC hB
    obtain ⟨L,_,hL⟩:=mem_biUnion.mp hC
    obtain ⟨v,hv⟩:=hA L hL
    obtain ⟨z,_,rfl⟩:=mem_image.mp hB
    cases hv
  have hLL : (↑(range (2*q+1)):Set ℕ).PairwiseDisjoint A := by
    intro L _ L' _ hNe
    change Disjoint (A L) (A L')
    rw [disjoint_left]
    intro C hC hC'
    obtain ⟨v,hv⟩:=hA L hC
    obtain ⟨v',hv'⟩:=hA L' hC'
    exact hNe (congrArg Prod.fst (Sum.inl.inj (hv.symm.trans hv')))
  have hVV (L : ℕ) : (↑(range N):Set ℕ).PairwiseDisjoint (S L) := by
    intro v _ v' _ hNe
    change Disjoint (S L v) (S L v')
    rw [disjoint_left]
    intro C hC hC'
    exact hNe (congrArg Prod.snd (Sum.inl.inj ((hS L v hC).symm.trans (hS L v' hC'))))
  have hMap (L v : ℕ) : Function.Injective
      (fun xs : Fin (L+1)↪ℕ=>OwnedMarkedCore.cone v L xs) := by
    intro xs ys h
    apply Function.Embedding.ext
    intro j
    exact congrFun (List.ofFn_injective (congrArg effectiveProxyOwnedWord h)) j
  have hB : Function.Injective OwnedMarkedCore.tetra := by
    intro z z' H
    exact Sum.inr.inj (congrArg effectiveProxyOwnedIndex H)
  change (∑ C∈((range (2*q+1)).biUnion A)∪B,f C)=_
  rw [sum_union hAB,sum_biUnion hLL]
  congr 1
  · apply sum_congr rfl
    intro L _
    rw [show A L=(range N).biUnion (S L) from rfl,sum_biUnion (hVV L)]
    apply sum_congr rfl
    intro v _
    exact sum_image (hMap L v).injOn
  · exact sum_image hB.injOn

#print axioms effective_proxy_actual_roster_sum
end
end JSP960.TrueFourCycle
