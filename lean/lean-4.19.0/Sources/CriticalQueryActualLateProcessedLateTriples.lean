module

public import CriticalQueryActualLateLiteralTriple
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Processed host labels in a fresh-neighbor deficit sum are exactly
the earlier FIFO ordinals. Applying the true three-position query
pointwise to that fixed set needs no conditioning on individual host
labels. -/
theorem fixed_count_old_surplus_triples_mean
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V)) (n : ℕ) (a : Path (IntegerAction W) n)
    (hL : PairReplayLedger G T W d Wh.r Wh.cap h)
    (hLen : h.length+n≤Wh.K)
    (hAct : ordinalCountScriptGood Wh.cap n (h.map Prod.fst) a)
    (hHalfRoot : 2*(Wh.K*Wh.Δ+Wh.K)≤Fintype.card V)
    (hHalfChild : ∀ w,2*(Wh.K*Wh.B+Wh.K+Wh.cap)≤(neighbors G w).card)
    (hNoEarlier : (chronologicalOrderedBirths h).length=0)
    (m : ℕ) (hMix : (FixedRawHostWindow.ω G Wh)^m*(2*(Fintype.card V:ℝ))≤1)
    (x y : Fin (ordinalFromCounts (finalHistory n (h.map Prod.fst) a)).known)
    (hHead : x.val=ordinalPopCount (finalHistory n (h.map Prod.fst) a)) (hOrder : x<y)
    (hFar : y.val∉ordinalClosedBall (ordinalFromCounts (finalHistory n (h.map Prod.fst) a)) (12*(m+1)) x.val)
    (hPhys : ∀ b : Path (OrderedArrival W V) n,
      0<(orderedFixedReferenceCounts G T W n h a).mass b→
      let s := finalHistory n h (zipCountLabels n a b)
      (ordinalFromCounts (finalHistory n (h.map Prod.fst) a)).known=(chronologicalOrderedBirths s).length ∧
        physicalProcessedOrdinals G T W s) :
    let Q := orderedFixedReferenceCounts G T W n h a
    let hist := fun b=>finalHistory n h (zipCountLabels n a b)
    let labels := fun b=>chronologicalOrderedBirths (hist b)
    pathMean Q (fun b=>∑ v∈(orderedFineCursor G T W (hist b)).state.processed,
      (tripleCodegree G ((labels b).getD x.val d) ((labels b).getD y.val d) v:ℝ))≤
      ((ordinalPast (ordinalFromCounts (finalHistory n (h.map Prod.fst) a)) x).card:ℝ)*
        frozenLiteralTripleBudget G Wh m := by
  classical
  let F := ordinalFromCounts (finalHistory n (h.map Prod.fst) a)
  let Q := orderedFixedReferenceCounts G T W n h a
  let hist := fun b=>finalHistory n h (zipCountLabels n a b)
  let labels := fun b=>chronologicalOrderedBirths (hist b)
  let f := fun b v => (tripleCodegree G ((labels b).getD x.val d) ((labels b).getD y.val d) v:ℝ)
  let U := ordinalPast F x
  have hMean : pathMean Q (fun b=>∑ v∈(orderedFineCursor G T W (hist b)).state.processed,f b v)=
      pathMean Q (fun b=>∑ z∈U,f b ((labels b).getD z.val d)) := by
    apply mean_congr_positive_atom
    intro b hb
    obtain ⟨hLenB,hN,hP⟩:=hPhys b hb
    change (orderedFineCursor G T W (hist b)).state.processed=
      ((labels b).take (ordinalPopCount ((hist b).map Prod.fst))).toFinset at hP
    rw [finalHistory_zipped_counts,←hHead] at hP
    rw [hP,←physical_past_ordinals_map (labels b) hN d F hLenB x,sum_map]
    rfl
  change pathMean Q (fun b=>∑ v∈(orderedFineCursor G T W (hist b)).state.processed,f b v)≤_
  rw [hMean]
  let Λ := frozenLiteralTripleBudget G Wh m
  have hF (z : Fin F.known) (hz : z∈U) :
      pathMean Q (fun b=>f b ((labels b).getD z.val d))≤Λ := by
    have hzx : z<x := (mem_filter.mp hz).2
    exact fixed_count_literal_far_triple_mean G Wh T W d h n a hL hLen hAct hHalfRoot hHalfChild
      hNoEarlier m hMix x y z hOrder.ne hzx.ne.symm (hzx.trans hOrder).ne.symm hFar
      (fun b hb=>⟨(hPhys b hb).1,(hPhys b hb).2.1⟩)
  unfold pathMean
  simp_rw [mul_sum]
  rw [sum_comm]
  change (∑ z∈U,pathMean Q (fun b=>f b ((labels b).getD z.val d)))≤_
  calc
    _≤∑ _z∈U,Λ := sum_le_sum hF
    _=_ := by simp only [sum_const,nsmul_eq_mul]; rfl

#print axioms fixed_count_old_surplus_triples_mean
end
end JSP960.CriticalQuery.FixedSample

