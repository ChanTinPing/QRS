module

public import CriticalQueryActualOldPhysicalSquare
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def liftedActualOldDebt (G : SimpleGraph V) [DecidableRel G.Adj] (W n : ℕ) (d : V)
    (z : Path (IntegerAction W×OrderedArrival W V) n) : ℝ :=
  let a := ((countLabelEquiv n).symm z).1
  let A := ordinalFromCounts (finalHistory n [] a)
  let L := chronologicalOrderedBirths (finalHistory n [] z)
  ∑ i : Fin A.known,(TrueChronology.oldHistoryLoss G univ (L.take i.val).toFinset (L.getD i.val d):ℝ)^2

def liftedOldGoodDebt (G : SimpleGraph V) [DecidableRel G.Adj] (W n cap : ℕ) (d : V)
    (z : Path (IntegerAction W×OrderedArrival W V) n) : ℝ := by
  classical
  exact if ordinalCountScriptGood cap n [] ((countLabelEquiv n).symm z).1 then liftedActualOldDebt G W n d z else 0

set_option maxHeartbeats 800000 in
theorem lifted_old_good_debt_mean (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (W : ℕ) (d : V) (hr : Wh.r≤(univ : Finset V).card)
    (L : List (IntegerAction W)→FiniteLaw (IntegerAction W))
    (n : ℕ) (hLen : n≤Wh.K)
    (hHalfRoot : 2*(Wh.K*Wh.Δ+Wh.K)≤Fintype.card V)
    (hHalfChild : ∀ w,2*(Wh.K*Wh.B+Wh.K+Wh.cap)≤(neighbors G w).card)
    (m : ℕ) (hMix : (FixedRawHostWindow.ω G Wh)^m*(2*(Fintype.card V:ℝ))≤1) :
    let P := pathLaw (orderedLiftKernel G (initCanonical univ Wh.r hr) W L) [] n
    let E := actualIsolatedTripleRate (V:=V) Wh.Δ Wh.B (10*(m+1))
    let C := ((2:ℝ)^m*4)^(10*(m+1))
    let K0 : ℝ := n*(Wh.cap+1)
    pathMean P (liftedOldGoodDebt G W n Wh.cap d)≤
      C*(K0^5*E^2+K0^3*(fivePatternFactor Wh.cap m 3:ℝ)*Wh.B*E+
        K0^2*(fivePatternFactor Wh.cap m 2:ℝ)*(Wh.B:ℝ)^2) := by
  classical
  let P := pathLaw L [] n
  let E := actualIsolatedTripleRate (V:=V) Wh.Δ Wh.B (10*(m+1))
  let C := ((2:ℝ)^m*4)^(10*(m+1))
  let K0 : ℝ := n*(Wh.cap+1)
  let B := C*(K0^5*E^2+K0^3*(fivePatternFactor Wh.cap m 3:ℝ)*Wh.B*E+
        K0^2*(fivePatternFactor Wh.cap m 2:ℝ)*(Wh.B:ℝ)^2)
  dsimp only
  rw [ordered_reference_fixed_counts_disintegrate]
  change pathMean P _≤B
  have hZip (a : Path (IntegerAction W) n) (z : Path (OrderedArrival W V) n) :
      ((countLabelEquiv n).symm (zipCountLabels n a z)).1=a := by
    exact congrArg Prod.fst ((countLabelEquiv n).symm_apply_apply (a,z))
  have hM (a : Path (IntegerAction W) n) :
      pathMean (orderedFixedReferenceCounts G (initCanonical univ Wh.r hr) W n [] a)
        (fun z=>liftedOldGoodDebt G W n Wh.cap d (zipCountLabels n a z))≤B := by
    unfold liftedOldGoodDebt
    simp only [hZip]
    by_cases ha : ordinalCountScriptGood Wh.cap n [] a
    · simp only [ite_eq_left ha]
      have hDebt (z : Path (OrderedArrival W V) n) :
          liftedActualOldDebt G W n d (zipCountLabels n a z)=
            ∑ i : Fin (ordinalFromCounts (finalHistory n [] a)).known,
              (TrueChronology.oldHistoryLoss G univ
                ((chronologicalOrderedBirths (finalHistory n [] (zipCountLabels n a z))).take i.val).toFinset
                ((chronologicalOrderedBirths (finalHistory n [] (zipCountLabels n a z))).getD i.val d):ℝ)^2 := by
        let F := fun a' : Path (IntegerAction W) n=>
          ∑ i : Fin (ordinalFromCounts (finalHistory n [] a')).known,
            (TrueChronology.oldHistoryLoss G univ
              ((chronologicalOrderedBirths (finalHistory n [] (zipCountLabels n a z))).take i.val).toFinset
              ((chronologicalOrderedBirths (finalHistory n [] (zipCountLabels n a z))).getD i.val d):ℝ)^2
        exact congrArg F (hZip a z)
      simp only [hDebt]
      have H := actual_empty_replay_old_host_square_bound G Wh W d hr n a hLen ha hHalfRoot hHalfChild m hMix
      dsimp only at H
      simpa only [B,C,E,K0] using H
    · simp only [ite_eq_right ha,pathMean,mul_zero,sum_const_zero]
      have he : 0≤E := by dsimp only [E,actualIsolatedTripleRate]; positivity
      have hc : 0≤C := by dsimp only [C]; positivity
      have hk : 0≤K0 := by dsimp only [K0]; positivity
      exact mul_nonneg hc (add_nonneg (add_nonneg (mul_nonneg (pow_nonneg hk _) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hk _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) he))
        (mul_nonneg (mul_nonneg (pow_nonneg hk _) (Nat.cast_nonneg _)) (sq_nonneg _)))
  unfold pathMean
  exact (sum_le_sum (fun a _=>mul_le_mul_of_nonneg_left (hM a) (P.nonneg a))).trans_eq
    (by rw [←sum_mul,P.total,one_mul])

#print axioms lifted_old_good_debt_mean
end
end JSP960.CriticalQuery.FixedSample
