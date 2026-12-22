module

public import CriticalQueryOrderedSiblingPrefix
@[expose] public section

/-! Microscopic stencil potentials through an entire physical batch.
The proof uses the actual without-replacement recursion, so different
connector walks may legally interleave at successive siblings of one
fixed prescribed-count row. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem physical_ordered_batch_potential
    (Φ : Finset V→List V→ℝ)
    (hStep : ∀ (B : Finset V) (hB : B.Nonempty) (hist : List V),
      pathMean (uniformRootLaw B hB) (fun x=>Φ (B.erase x) (x::hist))≤Φ B hist)
    (m : ℕ) (U : Finset V) (hU : m≤U.card) (h : List V) :
    pathMean (trueUniformOrderedDraw m U hU)
      (fun w=>Φ (U\drawnOrderFinset m w) ((drawnOrderList m w).reverse++h))≤Φ U h := by
  induction m generalizing U h with
  | zero =>
    change pathMean (nilLaw : FiniteLaw PUnit.{1}) (fun _=>Φ (U\∅) ([]++h))≤Φ U h
    simp [pathMean,nilLaw]
  | succ m ih =>
    let Q := mapLaw (uniformRootLaw U (card_pos.mp (Nat.zero_lt_succ m |>.trans_le hU))) some
    erw [trueUniformOrderedDraw,pathMean_join_exact,Fintype.sum_option]
    have h0 : Q.mass none=0 := uniformRootLaw_some_support U _ none
    change Q.mass none*_+(∑ x : V,Q.mass (some x)*_)≤_
    rw [h0,zero_mul,zero_add]
    have hP (x : V) (w : Path (Option V) m) :
        Φ (U\drawnOrderFinset (m+1) (some x,w))
          ((drawnOrderList (m+1) (some x,w)).reverse++h)=
        Φ ((U.erase x)\drawnOrderFinset m w)
          ((drawnOrderList m w).reverse++(x::h)) := by
      congr 1
      · ext y
        simp only [drawnOrderFinset,Option.elim_some,mem_sdiff,mem_insert,mem_erase]
        tauto
      · simp [drawnOrderList,List.reverse_cons,List.append_assoc]
    simp_rw [hP]
    have hE (x : V) : Q.mass (some x)*pathMean
        (if hx : x∈U then trueUniformOrderedDraw m (U.erase x) (by
          have e := card_erase_add_one hx
          omega) else dummy (emptyOrderedDraw m))
        (fun w=>Φ ((U.erase x)\drawnOrderFinset m w) ((drawnOrderList m w).reverse++(x::h)))≤
        (uniformRootLaw U (card_pos.mp (Nat.zero_lt_succ m |>.trans_le hU))).mass x*
          Φ (U.erase x) (x::h) := by
      rw [uniformRootLaw_some_support]
      change (if x∈U then 1/(U.card:ℝ) else 0)*_≤
        (if x∈U then 1/(U.card:ℝ) else 0)*Φ (U.erase x) (x::h)
      by_cases hx : x∈U
      · rw [ite_eq_left hx,dite_eq_left hx]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact ih _ _ _
      · rw [ite_eq_right hx,zero_mul,zero_mul]
    exact (sum_le_sum (fun x _=>hE x)).trans (hStep U _ h)

#print axioms physical_ordered_batch_potential
end
end JSP960.CriticalQuery.FixedSample

