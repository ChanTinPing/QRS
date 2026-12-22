module

public import CriticalQueryVisibleBillCoefficients
public import CriticalQueryTrueGuardedOracleTV
@[expose] public section

/-! Sum the concrete true visible cost along the actual canonical
path. This exposes exactly three remaining random totals: squared
offspring error, signed old-bin rates, and the linear active clipping. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FIFO FixedSample
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem raw_cost_is_sum_pre_read {Z : Type*} (cost : List Z→ℝ) (n : ℕ)
    (hs : List Z) (tr : Path Z n) :
    rawCostSum cost (finalHistory n hs tr)=rawCostSum cost hs+
      ∑ i : Fin n,cost (pathReadAt n hs tr i).1 := by
  induction n generalizing hs with
  | zero => simp [finalHistory]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    change rawCostSum cost (finalHistory n (tr.1::hs) tr.2)=_
    rw [ih]
    simp only [pathReadAt,Fin.cases_zero,Fin.cases_succ,rawCostSum]
    ring

def visibleRowMeanSquare (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (p : ℝ)
    (U : CanonicalCursor V) : ℝ :=
  match U.state.queue.current with
  | [] => 0
  | x::_ => (cursorQ U*((hostHits G x U.state.unseen).card:ℝ)-
      ((r-(knownRetained U.state).card:ℕ):ℝ)*p)^2

def visibleRowSlotError (G : SimpleGraph V) [DecidableRel G.Adj] (J B : ℕ) (c : ℝ)
    (U : CanonicalCursor V) : ℝ :=
  match U.state.queue.current with
  | [] => 0
  | x::old => rankSlotDeviation G x (rankBinPart (J:=J) B (old++U.state.queue.next)) c

theorem actual_true_visible_path_bill_sum
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (r J B W K : ℕ)
    (p u c C h D H Q d : ℝ)
    (hb : 0<B) (hu : 0≤u) (hc : 0≤c) (hC : 0≤C) (hh : 0<h) (hD0 : 0≤D) (hHH : D<H)
    (hd : 0≤d)
    (tr : Path (Arrival (V:=V)) K)
    (ok : List (VisibleFIFOReport (Fin (J+1)) W)→Prop)
    (hOk : ∀ i : Fin K,ok (readHistory (trueVisibleFIFOReadout G T W (rankBin J B))
      (pathReadAt K [] tr i).1))
    (hGate : ∀ i : Fin K,trueRankPoissonReadGuard G T r J B W p h (pathReadAt K [] tr i).1)
    (hDeg : ∀ x,degreeReal G x≤D)
    (hPopulation : ∀ i : Fin K,H≤((truePathCursor G T K tr i.val).state.unseen.card:ℝ))
    (hQ : ∀ i : Fin K,cursorQ (truePathCursor G T K tr i.val)≤Q)
    (hDriftQ : ∀ i : Fin K,|cursorQ (truePathCursor G T K tr i.val)-u|≤d)
    (hWidth : ∀ i : Fin K,(active (truePathCursor G T K tr i.val).state.queue).length≤W) :
    let out := trueVisibleFIFOReadout G T W (rankBin J B)
    let cost := extraLatchedRawCost out ok (trueRankPoissonCost G T r J B W p u c C h)
    let base := 8*(D/(H-D))+4*D*Q^2+(Q*(W:ℝ)*C+u*c*W)^2/h+2*d*c*W
    rawCostSum cost (finalHistory K [] tr)≤
      (K:ℝ)*base+
      (∑ i : Fin K,visibleRowMeanSquare G r p (truePathCursor G T K tr i.val))/h+
      2*Q*(∑ i : Fin K,visibleRowSlotError G J B c (truePathCursor G T K tr i.val))+
      4*Q*(∑ i : Fin K,actualCursorActiveClip G univ (truePathCursor G T K tr i.val)) := by
  dsimp only
  let out := trueVisibleFIFOReadout G T W (rankBin J B)
  let cost := extraLatchedRawCost out ok (trueRankPoissonCost G T r J B W p u c C h)
  let base := 8*(D/(H-D))+4*D*Q^2+(Q*(W:ℝ)*C+u*c*W)^2/h+2*d*c*W
  change rawCostSum cost (finalHistory K [] tr)≤_
  rw [raw_cost_is_sum_pre_read]
  simp only [rawCostSum,zero_add]
  have hPer (i : Fin K) :
      let U := truePathCursor G T K tr i.val
      cost (pathReadAt K [] tr i).1 ≤ base+visibleRowMeanSquare G r p U/h+
        2*Q*visibleRowSlotError G J B c U+4*Q*actualCursorActiveClip G univ U := by
    dsimp only
    let U := truePathCursor G T K tr i.val
    have hU : canonicalHistory G T (pathReadAt K [] tr i).1=U := by
      simp only [U,truePathCursor,dite_eq_left i.isLt]
    unfold cost extraLatchedRawCost
    rw [ite_eq_left (show ok (readHistory out (pathReadAt K [] tr i).1) from hOk i)]
    unfold trueRankPoissonCost
    rw [ite_eq_left (hGate i)]
    have hNG := (hGate i).2
    change (match (canonicalHistory G T (pathReadAt K [] tr i).1).state.queue.current with
      | [] => _
      | x::old => TrueRankPopGate G T r J B W p h (pathReadAt K [] tr i).1 x old) at hNG
    rw [hU] at hNG ⊢
    have hBase : 0≤base := by
      have ht := div_nonneg hD0 (sub_pos.mpr hHH).le
      dsimp only [base]
      positivity
    cases hX : U.state.queue.current with
    | nil => simpa only [visibleRowMeanSquare,visibleRowSlotError,actualCursorActiveClip,
        show (truePathCursor G T K tr i.val).state.queue.current=[] from hX,
        zero_div,mul_zero,add_zero] using hBase
    | cons x old =>
      rw [hX] at hNG
      let A := old++U.state.queue.next
      let parts := rankBinPart (J:=J) B A
      have hN : (x::A).Nodup := by simpa only [hU,A] using hNG.old_noDup
      have hCap : A.length≤(J+1)*B := by simpa only [hU,A] using hNG.capacity
      have hTot := rankBinParts_total (J:=J) B hb A (List.nodup_cons.mp hN).2 hCap
      have hW : A.length≤W := by
        have hw := hWidth i
        change (active U.state.queue).length≤W at hw
        simp only [active,hX,List.cons_append,List.length_cons] at hw
        change A.length+1≤W at hw
        omega
      have hL : (A.toFinset.card:ℝ)≤W := by
        exact_mod_cast (List.toFinset_card_le A).trans hW
      have hParts : (∑ j,((parts j).length:ℝ))≤W := by
        rw [←Nat.cast_sum,hTot]
        exact_mod_cast hW
      have hDeg' : ((hostHits G x U.state.unseen).card:ℝ)≤D := by
        apply le_trans _ (hDeg x)
        unfold degreeReal neighbors
        exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ _))
      have hm := true_visible_pop_bill_coefficients G x U.state.unseen A.toFinset parts
        (r-(knownRetained U.state).card) (cursorQ U) u c p C h D H Q W d
        hu hc hC hh hD0 hHH (by unfold cursorQ; positivity) (hQ i) (hDriftQ i)
        (hPopulation i) hDeg' hL hParts
      change visiblePopBill G x U.state.unseen A.toFinset parts
        (r-(knownRetained U.state).card) (cursorQ U) u c p C h≤_
      simp only [visibleRowMeanSquare,visibleRowSlotError,actualCursorActiveClip,show
        (truePathCursor G T K tr i.val).state.queue.current=x::old from hX]
      change _≤base+(cursorQ U*((hostHits G x U.state.unseen).card:ℝ)-
        ((r-(knownRetained U.state).card:ℕ):ℝ)*p)^2/h+
        2*Q*rankSlotDeviation G x parts c+4*Q*rankRowClipping G x U.state.unseen A.toFinset
      dsimp only [base]
      linarith only [hm]
  have hTotal := sum_le_sum (fun i (_ : i∈(univ : Finset (Fin K)))=>hPer i)
  apply hTotal.trans_eq
  simp only [sum_add_distrib,←sum_div,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rfl

#print axioms actual_true_visible_path_bill_sum
end
end JSP960.CriticalQuery.Predictable
