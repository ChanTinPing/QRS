module

public import CriticalQueryActualLiftedPositiveHostScore
public import CriticalQueryActualOldReferenceTail
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def liftedActualHostScore (f : V→ℝ) (W n : ℕ) (d : V)
    (z : Path (IntegerAction W×OrderedArrival W V) n) : ℝ :=
  let a := ((countLabelEquiv n).symm z).1
  let A := ordinalFromCounts (finalHistory n [] a)
  let L := chronologicalOrderedBirths (finalHistory n [] z)
  ∑ i : Fin A.known,f (L.getD i.val d)

def liftedGoodHostScore (f : V→ℝ) (W n cap : ℕ) (d : V)
    (z : Path (IntegerAction W×OrderedArrival W V) n) : ℝ := by
  classical
  exact if ordinalCountScriptGood cap n [] ((countLabelEquiv n).symm z).1 then
    liftedActualHostScore f W n d z else 0

set_option maxHeartbeats 600000 in
theorem actual_lifted_host_L1_score_mean
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (W : ℕ) (d : V) (hr : Wh.r≤(univ : Finset V).card)
    (L : List (IntegerAction W)→FiniteLaw (IntegerAction W))
    (n : ℕ) (hLen : n≤Wh.K)
    (hHalfRoot : 2*(Wh.K*Wh.Δ+Wh.K)≤Fintype.card V)
    (hHalfChild : ∀ w,2*(Wh.K*Wh.B+Wh.K+Wh.cap)≤(neighbors G w).card)
    (m : ℕ) (hMix : (FixedRawHostWindow.ω G Wh)^m*(2*(Fintype.card V:ℝ))≤1)
    (f : V→ℝ) (hf : ∀ x,0≤f x) :
    let P := pathLaw (orderedLiftKernel G (initCanonical univ Wh.r hr) W L) [] n
    pathMean P (liftedGoodHostScore f W n Wh.cap d)≤
      ((n:ℝ)*(Wh.cap+1))*(oneOrdinalScoreFactor m*((∑ x,f x)/(Fintype.card V:ℝ))) := by
  classical
  let P := pathLaw L [] n
  let B := ((n:ℝ)*(Wh.cap+1))*(oneOrdinalScoreFactor m*((∑ x,f x)/(Fintype.card V:ℝ)))
  dsimp only
  rw [ordered_reference_fixed_counts_disintegrate]
  change pathMean P _≤B
  have hZip (a : Path (IntegerAction W) n) (z : Path (OrderedArrival W V) n) :
      ((countLabelEquiv n).symm (zipCountLabels n a z)).1=a :=
    congrArg Prod.fst ((countLabelEquiv n).symm_apply_apply (a,z))
  have hScore (a : Path (IntegerAction W) n) (z : Path (OrderedArrival W V) n) :
      liftedActualHostScore f W n d (zipCountLabels n a z)=
        ∑ i : Fin (ordinalFromCounts (finalHistory n [] a)).known,
          f ((chronologicalOrderedBirths (finalHistory n [] (zipCountLabels n a z))).getD i.val d) := by
    let X := fun a' : Path (IntegerAction W) n=>∑ i : Fin (ordinalFromCounts (finalHistory n [] a')).known,
      f ((chronologicalOrderedBirths (finalHistory n [] (zipCountLabels n a z))).getD i.val d)
    exact congrArg X (hZip a z)
  have hM (a : Path (IntegerAction W) n) :
      pathMean (orderedFixedReferenceCounts G (initCanonical univ Wh.r hr) W n [] a)
        (fun z=>liftedGoodHostScore f W n Wh.cap d (zipCountLabels n a z))≤B := by
    unfold liftedGoodHostScore
    simp only [hZip]
    by_cases ha : ordinalCountScriptGood Wh.cap n [] a
    · simp only [ite_eq_left ha,hScore]
      exact actual_empty_replay_positive_host_score G Wh W d hr n a hLen ha hHalfRoot hHalfChild m hMix f hf
    · simp only [ite_eq_right ha,pathMean,mul_zero,sum_const_zero]
      dsimp only [B,oneOrdinalScoreFactor]
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
        (div_nonneg (sum_nonneg fun x _=>hf x) (Nat.cast_nonneg _)))
  unfold pathMean
  exact (sum_le_sum (fun a _=>mul_le_mul_of_nonneg_left (hM a) (P.nonneg a))).trans_eq
    (by rw [←sum_mul,P.total,one_mul])

theorem actual_lifted_host_score_tail
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (W : ℕ) (d : V) (hr : Wh.r≤(univ : Finset V).card)
    (L : List (IntegerAction W)→FiniteLaw (IntegerAction W))
    (n : ℕ) (hLen : n≤Wh.K)
    (hHalfRoot : 2*(Wh.K*Wh.Δ+Wh.K)≤Fintype.card V)
    (hHalfChild : ∀ w,2*(Wh.K*Wh.B+Wh.K+Wh.cap)≤(neighbors G w).card)
    (m : ℕ) (hMix : (FixedRawHostWindow.ω G Wh)^m*(2*(Fintype.card V:ℝ))≤1)
    (f : V→ℝ) (hf : ∀ x,0≤f x) (η : ℝ) (hη : 0<η) :
    let P := pathLaw (orderedLiftKernel G (initCanonical univ Wh.r hr) W L) [] n
    probability P (fun w=>η<liftedGoodHostScore f W n Wh.cap d w)≤
      (((n:ℝ)*(Wh.cap+1))*(oneOrdinalScoreFactor m*((∑ x,f x)/(Fintype.card V:ℝ))))/η := by
  have hnn (w) : 0≤liftedGoodHostScore f W n Wh.cap d w := by
    unfold liftedGoodHostScore
    split
    · exact sum_nonneg (fun _ _=>hf _)
    · exact le_rfl
  exact (nonnegative_path_mean_tail _ _ hnn η hη).trans (div_le_div_of_nonneg_right
    (actual_lifted_host_L1_score_mean G Wh W d hr L n hLen hHalfRoot hHalfChild m hMix f hf) hη.le)

#print axioms actual_lifted_host_score_tail
end
end JSP960.CriticalQuery.FixedSample
