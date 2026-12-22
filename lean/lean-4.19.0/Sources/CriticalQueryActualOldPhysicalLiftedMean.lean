module

public import CriticalQueryActualOldCostTape
public import CriticalQueryActualOldLiftedMean
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem physical_old_cost_sum_append
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W : ℕ)
    (n : ℕ) (h : List (IntegerAction W×OrderedArrival W V))
    (z : Path (IntegerAction W×OrderedArrival W V) n) :
    costSum (physicalOldLocalSquare G T W) (finalHistory n h z)=
      costSum (physicalOldLocalSquare G T W) h+physicalOldSuffixSquare G T W n h z := by
  induction n generalizing h with
  | zero => simp [finalHistory,physicalOldSuffixSquare]
  | succ n ih =>
    change costSum (physicalOldLocalSquare G T W) (finalHistory n (z.1::h) z.2)=_
    rw [ih,costSum,physicalOldSuffixSquare,add_assoc]

theorem fixed_script_physical_old_quadratic_bound_from_debt
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (W : ℕ) (d : V) (hr : Wh.r≤(univ : Finset V).card)
    (n : ℕ) (a : Path (IntegerAction W) n) (hLen : n≤Wh.K)
    (ha : ordinalCountScriptGood Wh.cap n [] a)
    (z : Path (OrderedArrival W V) n)
    (hz : 0<(orderedFixedReferenceCounts G (initCanonical univ Wh.r hr) W n [] a).mass z) :
    let T := initCanonical (univ : Finset V) Wh.r hr
    let w := zipCountLabels n a z
    costSum (physicalOldLocalSquare G T W) (finalHistory n [] w)≤
      liftedOldGoodDebt G W n Wh.cap d w := by
  dsimp only
  let T := initCanonical (univ : Finset V) Wh.r hr
  let w := zipCountLabels n a z
  let h := finalHistory n [] w
  let A := ordinalFromCounts (finalHistory n [] a)
  let L := chronologicalOrderedBirths h
  have hHis : h.map Prod.fst=finalHistory n [] a := finalHistory_zipped_counts n [] a z
  have hHead := actual_ordinal_empty_start_suffix Wh.cap n a ha
  have hPop : ordinalPopCount (h.map Prod.fst)≤A.known := by
    rw [hHis]
    exact hHead.1
  have hInit := pair_replay_initial_full_host G W d Wh.r Wh.cap hr
  have hQ : ordinalQueueSuffix (ordinalFromCounts ([] : List (IntegerAction W))) 0 := by
    simp [ordinalQueueSuffix,ordinalFromCounts]
  have H := physical_old_suffix_square_prefix_difference G Wh T W d n [] a z hInit
    (by simpa using hLen) ha hQ ⟨List.nodup_nil,rfl⟩ hz
  change physicalOldSuffixSquare G T W n [] w=
    physicalOldOrdinalPrefixSquare G d L (ordinalPopCount (h.map Prod.fst))-
      physicalOldOrdinalPrefixSquare G d L 0 at H
  simp only [physicalOldOrdinalPrefixSquare,range_zero,sum_empty,sub_zero] at H
  classical
  have hZip : ((countLabelEquiv n).symm w).1=a :=
    congrArg Prod.fst ((countLabelEquiv n).symm_apply_apply (a,z))
  change costSum (physicalOldLocalSquare G T W) (finalHistory n [] w)≤liftedOldGoodDebt G W n Wh.cap d w
  rw [physical_old_cost_sum_append,costSum,zero_add,H,liftedOldGoodDebt,ite_eq_left (by rwa [hZip])]
  unfold liftedActualOldDebt
  rw [hZip]
  change (∑ i∈range (ordinalPopCount (h.map Prod.fst)),(ordinalHostOldLoss G L d i:ℝ)^2)≤
    ∑ i : Fin A.known,(ordinalHostOldLoss G L d i.val:ℝ)^2
  rw [Fin.sum_univ_eq_sum_range (fun i=>(ordinalHostOldLoss G L d i:ℝ)^2)]
  exact sum_le_sum_of_subset_of_nonneg (fun _ hi=>mem_range.mpr ((mem_range.mp hi).trans_le hPop)) (fun _ _ _=>sq_nonneg _)

def liftedPhysicalOldGoodCost (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V)
    (W n cap : ℕ) (w : Path (IntegerAction W×OrderedArrival W V) n) : ℝ := by
  classical
  exact if ordinalCountScriptGood cap n [] ((countLabelEquiv n).symm w).1 then
    costSum (physicalOldLocalSquare G T W) (finalHistory n [] w) else 0

theorem actual_physical_old_square_lifted_mean
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (W : ℕ) (d : V) (hr : Wh.r≤(univ : Finset V).card)
    (L : List (IntegerAction W)→FiniteLaw (IntegerAction W))
    (n : ℕ) (hLen : n≤Wh.K)
    (hHalfRoot : 2*(Wh.K*Wh.Δ+Wh.K)≤Fintype.card V)
    (hHalfChild : ∀ w,2*(Wh.K*Wh.B+Wh.K+Wh.cap)≤(neighbors G w).card)
    (m : ℕ) (hMix : (FixedRawHostWindow.ω G Wh)^m*(2*(Fintype.card V:ℝ))≤1) :
    let T := initCanonical (univ : Finset V) Wh.r hr
    let P := pathLaw (orderedLiftKernel G T W L) [] n
    let E := actualIsolatedTripleRate (V:=V) Wh.Δ Wh.B (10*(m+1))
    let C := ((2:ℝ)^m*4)^(10*(m+1))
    let K0 : ℝ := n*(Wh.cap+1)
    pathMean P (liftedPhysicalOldGoodCost G T W n Wh.cap)≤
      C*(K0^5*E^2+K0^3*(fivePatternFactor Wh.cap m 3:ℝ)*Wh.B*E+
        K0^2*(fivePatternFactor Wh.cap m 2:ℝ)*(Wh.B:ℝ)^2) := by
  classical
  let T := initCanonical (univ : Finset V) Wh.r hr
  let P := pathLaw (orderedLiftKernel G T W L) [] n
  let f := liftedPhysicalOldGoodCost G T W n Wh.cap
  have hp : pathMean P f≤pathMean P (liftedOldGoodDebt G W n Wh.cap d) := by
    dsimp only [P]
    rw [ordered_reference_fixed_counts_disintegrate,ordered_reference_fixed_counts_disintegrate]
    unfold pathMean
    apply sum_le_sum
    intro a _
    apply mul_le_mul_of_nonneg_left _ (FiniteLaw.nonneg _ _)
    apply sum_le_sum
    intro z _
    let Q := orderedFixedReferenceCounts G T W n [] a
    change Q.mass z*f (zipCountLabels n a z)≤Q.mass z*liftedOldGoodDebt G W n Wh.cap d (zipCountLabels n a z)
    have hZip : ((countLabelEquiv n).symm (zipCountLabels n a z)).1=a :=
      congrArg Prod.fst ((countLabelEquiv n).symm_apply_apply (a,z))
    by_cases hz : 0<Q.mass z
    · apply mul_le_mul_of_nonneg_left _ (Q.nonneg z)
      unfold f liftedPhysicalOldGoodCost
      simp only [hZip]
      by_cases ha : ordinalCountScriptGood Wh.cap n [] a
      · rw [ite_eq_left ha]
        exact fixed_script_physical_old_quadratic_bound_from_debt G Wh W d hr n a hLen ha z hz
      · simp only [ite_eq_right ha,liftedOldGoodDebt,hZip,le_refl]
    · rw [le_antisymm (not_lt.mp hz) (Q.nonneg z),zero_mul,zero_mul]
  exact hp.trans (lifted_old_good_debt_mean G Wh W d hr L n hLen hHalfRoot hHalfChild m hMix)

#print axioms actual_physical_old_square_lifted_mean
end
end JSP960.CriticalQuery.FixedSample
