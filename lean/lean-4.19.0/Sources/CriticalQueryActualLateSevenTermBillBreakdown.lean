module

public import CriticalQueryActualLateSevenTermPathTV
public import CriticalQueryActualLatePerronPair
public import CriticalQueryActualLateSeenPopulation
public import CriticalQueryActualLatePopHostScore
public import CriticalQueryActualOldCostTape
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def latePhysicalSquareCommon (p D n K B J A F C T : ℝ) : ℝ :=
  p^2+3*(T^2+A^2*K*C)+J^2+K^2*(p*D-D^2/n)^2+
    3*p^2*((K^2*B/2)^2+J^2+K*F)

theorem latePhysicalSquareCommon_nonneg (p D n K B J A F C T : ℝ)
    (hK : 0≤K) (hF : 0≤F) (hC : 0≤C) :
    0≤latePhysicalSquareCommon p D n K B J A F C T := by
  unfold latePhysicalSquareCommon
  positivity

theorem actual_late_seven_term_row_breakdown
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V) (D : ℝ) (φ : V→ℝ) (J A F C U : ℝ)
    (h : List (IntegerAction W×OrderedArrival W V))
    (hl : PairReplayLedger G T W d Wh.r Wh.cap h) (hLen : h.length≤Wh.K)
    (hJ : ((orderedFineCursor G T W h).state.roots.card:ℝ)≤J)
    (hF : (∑ x∈(orderedFineCursor G T W h).state.processed,(degreeReal G x-D)^2)≤F)
    (hC : (∑ x∈(orderedFineCursor G T W h).state.processed,(φ x-1)^2)≤C)
    (hU : ∀ y,|scoreSum (codegreeResidual G φ y) (orderedFineCursor G T W h).state.processed|≤U)
    (hA : ∀ y,|coeff (fun x=>codegreeOff G x y) φ|≤A) :
    let n : ℝ := Fintype.card V
    let p := D/(n-1)
    let K : ℝ := Wh.K
    let S := orderedFineCursor G T W h
    literalLateRowSquareDebt G D S≤
      actualLatePopHostScore G T W (fun x=>(degreeReal G x-D)^2) h+
      physicalOldLocalSquare G T W h+
      3*K^2*actualLatePopHostScore G T W (fun y=>(coeff (fun x=>codegreeOff G x y) φ-D^2/n)^2) h+
      latePhysicalSquareCommon p D n K Wh.B J A F C U := by
  let n : ℝ := Fintype.card V
  let p := D/(n-1)
  let K : ℝ := Wh.K
  let S := orderedFineCursor G T W h
  let j : ℝ := S.state.processed.card
  have hj : j≤K := by
    change ((orderedFineCursor G T W h).state.processed.card:ℝ)≤(Wh.K:ℝ)
    exact_mod_cast hl.proc.trans hLen
  have hK : 0≤K := by dsimp [K]; positivity
  have hj0 : 0≤j := by dsimp [j]; positivity
  have hJ0 : 0≤J := (Nat.cast_nonneg _).trans hJ
  have hF0 : 0≤F := (sum_nonneg fun _ _=>sq_nonneg _).trans hF
  have hC0 : 0≤C := (sum_nonneg fun _ _=>sq_nonneg _).trans hC
  have hJ2 : (S.state.roots.card:ℝ)^2≤J^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hJ _
  have hK2 : j^2≤K^2 := pow_le_pow_left₀ hj0 hj _
  dsimp only
  cases hNow : S.state.queue.current with
  | nil =>
    have hp' : (orderedFineCursor G T W h).state.queue.current=[] := hNow
    simp only [literalLateRowSquareDebt,actualLatePopHostScore,physicalOldLocalSquare,hp',
      add_zero,zero_add,mul_zero]
    exact latePhysicalSquareCommon_nonneg _ _ _ _ _ _ _ _ _ _ hK hF0 hC0
  | cons x xs =>
    let b : ℝ := Wh.B
    let a := coeff (fun y=>codegreeOff G y x) φ
    let pair := (∑ y∈S.state.processed,codegreeOff G y x)-j*(D^2/n)
    let seen := n-(S.state.unseen.card:ℝ)-D*j
    let root : ℝ := physicalForcedNeighborLoss G S.state.processed S.state.roots x
    let old : ℝ := TrueChronology.oldHistoryLoss G univ S.state.processed x
    have hp' : (orderedFineCursor G T W h).state.queue.current=x::xs := hNow
    have hRoot : root≤(S.state.roots.card:ℝ) := by
      change ((physicalForcedNeighborLoss G S.state.processed S.state.roots x):ℝ)≤_
      apply Nat.cast_le.mpr
      unfold physicalForcedNeighborLoss
      exact card_le_card (sdiff_subset.trans inter_subset_right)
    have hRoot2 := pow_le_pow_left₀ (show 0≤root by dsimp [root]; positivity) (hRoot.trans hJ) 2
    have hCol : pair^2≤3*(U^2+A^2*j*(∑ y∈S.state.processed,(φ y-1)^2)+j^2*(a-D^2/n)^2) :=
      actual_codegree_pair_use_population_L2 G φ x S.state.processed D A U (hA x) (hU x)
    have hCol' : pair^2≤3*(U^2+A^2*K*C+K^2*(a-D^2/n)^2) := by
      apply hCol.trans
      have hac := mul_le_mul
        (mul_le_mul_of_nonneg_left hj (sq_nonneg A)) hC
        (sum_nonneg fun _ _=>sq_nonneg _) (by positivity : 0≤A^2*K)
      have hkc := mul_le_mul_of_nonneg_right hK2 (sq_nonneg (a-D^2/n))
      linarith only [hac,hkc]
    have hs0 := actual_late_seen_population_L2 G T W Wh.r Wh.cap d h hl b D (by positivity)
      (fun y z hzy=>Wh.codegrees z y hzy.symm)
    change (n-(S.state.unseen.card:ℝ)-j*D)^2≤_ at hs0
    have hs0' : seen^2≤3*((j^2*b/2)^2+(S.state.roots.card:ℝ)^2+
        j*(∑ y∈S.state.processed,(degreeReal G y-D)^2)) := by
      simpa only [seen,mul_comm D j] using hs0
    have hb0 : 0≤b := by dsimp [b]; positivity
    have hs1 : (j^2*b/2)^2≤(K^2*b/2)^2 :=
      pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK2 hb0) (by norm_num)) _
    have hs2 := mul_le_mul hj hF (sum_nonneg fun _ _=>sq_nonneg _) hK
    have hSeen : (p*seen)^2≤3*p^2*((K^2*b/2)^2+J^2+K*F) := by
      rw [mul_pow]
      have hSs : seen^2≤3*((K^2*b/2)^2+J^2+K*F) := by
        linarith only [hs0',hs1,hs2,hJ2]
      exact (mul_le_mul_of_nonneg_left hSs (sq_nonneg p)).trans_eq (by ring)
    have hClean : (j*(p*D-D^2/n))^2≤K^2*(p*D-D^2/n)^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hK2 (sq_nonneg _)
    simp only [literalLateRowSquareDebt,actualLatePopHostScore,physicalOldLocalSquare,hp']
    change (degreeReal G x-D)^2+p^2+pair^2+old^2+root^2+
      (j*(p*D-D^2/n))^2+(p*seen)^2≤ (degreeReal G x-D)^2+old^2+
        3*K^2*(a-D^2/n)^2+latePhysicalSquareCommon p D n K b J A F C U
    unfold latePhysicalSquareCommon
    linarith only [hCol',hRoot2,hClean,hSeen]

#print axioms actual_late_seven_term_row_breakdown
end
end JSP960.CriticalQuery.FixedSample
