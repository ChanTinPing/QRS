module

public import CriticalQueryRawMultiMarkBound
@[expose] public section

namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample Poissonization
noncomputable section
variable {A : Type*} [Fintype A] [DecidableEq A]

omit [Fintype A] [DecidableEq A] in
def snocMarkPath : (n : ℕ)→Path A n→A→Path A (n+1)
  | 0,_,a => (a,PUnit.unit)
  | n+1,w,a => (w.1,snocMarkPath n w.2 a)

def fixedIndependentMarkProduct (Q : ℕ→FiniteLaw A) : (n : ℕ)→FiniteLaw (Path A n)
  | 0=>nilLaw
  | n+1=>mapLaw (join (fixedIndependentMarkProduct Q n) (fun _=>Q n))
      (fun wa=>snocMarkPath n wa.1 wa.2)

theorem late_full_mark_tv_of_local_prefix_budgets
    (R : (n : ℕ)→FiniteLaw (Path A n)) (Q : ℕ→FiniteLaw A) (e : ℕ→ℝ)
    (h0 : R 0=nilLaw)
    (n : ℕ) (he : ∀ k<n,halfMassL1 (R (k+1))
      (mapLaw (join (R k) (fun _=>Q k)) (fun wa=>snocMarkPath k wa.1 wa.2))≤e k) :
    halfMassL1 (R n) (fixedIndependentMarkProduct Q n)≤∑ k∈range n,e k := by
  induction n with
  | zero => simp [h0,fixedIndependentMarkProduct,halfMassL1]
  | succ n ih =>
    let P := (mapLaw (join (R n) (fun _=>Q n)) (fun wa=>snocMarkPath n wa.1 wa.2))
    have hH : halfMassL1 (R (n+1)) P≤e n := he n (Nat.lt_succ_self _)
    have hT : halfMassL1 P (fixedIndependentMarkProduct Q (n+1))≤halfMassL1 (R n) (fixedIndependentMarkProduct Q n) := by
      unfold P
      change halfMassL1 (mapLaw (join (R n) (fun _=>Q n)) (fun wa=>snocMarkPath n wa.1 wa.2))
        (mapLaw (join (fixedIndependentMarkProduct Q n) (fun _=>Q n)) (fun wa=>snocMarkPath n wa.1 wa.2))≤_
      apply (halfMassL1_mapLaw_contraction _ _ _).trans
      exact (halfMassL1_join (R n) (fixedIndependentMarkProduct Q n) _ _).trans_eq
        (by simp [halfMassL1,pathMean])
    have hInd := ih (fun k hk=>he k (hk.trans (Nat.lt_succ_self _)))
    rw [sum_range_succ]
    exact (halfMassL1_triangle _ P _).trans
      ((add_le_add hH (hT.trans hInd)).trans_eq (add_comm _ _))

#print axioms late_full_mark_tv_of_local_prefix_budgets
end
end JSP960.CriticalQuery.Predictable
