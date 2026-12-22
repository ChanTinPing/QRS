module

public import CriticalQueryActualExactQuota
public import CriticalQueryChronologicalLateRate
@[expose] public section

/-! This is the true adaptive row against the same calibrated
reference parameter: both use the same number of still-retained
vertices, not merely asymptotically close inventories. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem actual_aligned_capped_reference_row_hsq
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V)
    (W r C : ℕ) (d : V) (p a t : ℝ) (hp : 0<p) (hp1 : p<1) (ha : 0<a) (ht : 0≤t)
    (h : List (IntegerAction W×OrderedArrival W V))
    (hLedger : PairReplayLedger G T W d r C h) (hQ : physicalExactQuota G T W r h)
    (hReg : ∀ x xs,(orderedFineCursor G T W h).state.queue.current=x::xs→
      let S := orderedFineCursor G T W h
      physicalCountRegular (hostHits G x S.state.unseen).card S.quota S.state.unseen.card S.quota W p a) :
    let S := orderedFineCursor G T W h
    let L := cappedIntegerReference p hp hp1 C (literalReferenceRemaining r)
    hsq (orderedTrueKernel G T W h) (orderedLiftKernel G T W L h)≤
      match S.state.queue.current with
      | []=>0
      | x::_ =>
        let m : ℝ := (hostHits G x S.state.unseen).card
        let k : ℝ := S.quota
        let N : ℝ := S.state.unseen.card
        let q := k/N
        2*(16*(m/(N-m))+8*m*q^2+2*k*p^2+(m*q-k*p)^2/a)+
          4*Real.exp (k*p*(Real.exp t-1)-t*C) := by
  classical
  let S := orderedFineCursor G T W h
  have hRef := actual_physical_exact_quota_matches_reference G T W d h r C hLedger hQ
  have H := actual_ordered_capped_lift_step_bound G T W C p a t hp hp1 ha ht (literalReferenceRemaining r) h
  change literalReferenceRemaining r (h.map Prod.fst)=
    (if S.state.queue.current=[] then none else some S.quota) at hRef
  dsimp only at H ⊢
  change _≤cappedIntegerRowBill G W C p a t (literalReferenceRemaining r (h.map Prod.fst))
    (canonicalArrival S) at H

  cases hc : S.state.queue.current with
  | nil =>
    have hEq : literalReferenceRemaining r (h.map Prod.fst)=none := by
      simpa only [hc,ite_true] using hRef
    rw [hEq] at H
    by_cases hR : S.state.unseen.Nonempty ∧ 0<S.quota
    · simpa only [canonicalArrival,hc,dite_eq_left hR,cappedIntegerRowBill,pairIntegerAllowance] using H
    · simpa only [canonicalArrival,hc,dite_eq_right hR,cappedIntegerRowBill,pairIntegerAllowance] using H
  | cons x xs =>
    have hEq : literalReferenceRemaining r (h.map Prod.fst)=some S.quota := by
      simpa only [hc,List.cons_ne_nil,ite_false] using hRef
    rw [hEq] at H
    have hOk : physicalCountRegular (hostHits G x S.state.unseen).card S.quota S.state.unseen.card S.quota W p a := hReg x xs hc
    simp only [canonicalArrival,hc,cappedIntegerRowBill,pairIntegerAllowance,physicalCountAllowance] at H
    rw [ite_eq_left hOk] at H
    exact H

#print axioms actual_aligned_capped_reference_row_hsq
end
end JSP960.CriticalQuery.FixedSample
