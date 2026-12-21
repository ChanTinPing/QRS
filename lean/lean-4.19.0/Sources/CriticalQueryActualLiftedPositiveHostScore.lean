module

public import CriticalQueryActualOldPhysicalSquare
public import CriticalQueryActualStencilLiftedScores
@[expose] public section

/-! An arbitrary nonnegative host score is integrated under the actual
count-driven host-label history. Crucially the bound is by its population
mean, not its sup norm or an unsupported independence assumption. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def oneOrdinalScoreFactor (m : ℕ) : ℝ :=
  (((2:ℝ)^m*4)^(2*(m+1)))*4^(2*(m+1))

set_option maxHeartbeats 700000 in
theorem actual_empty_replay_positive_host_score
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (W : ℕ) (d : V) (hr : Wh.r≤(univ : Finset V).card)
    (n : ℕ) (a : Path (IntegerAction W) n) (hLen : n≤Wh.K)
    (hAct : ordinalCountScriptGood Wh.cap n [] a)
    (hHalfRoot : 2*(Wh.K*Wh.Δ+Wh.K)≤Fintype.card V)
    (hHalfChild : ∀ w,2*(Wh.K*Wh.B+Wh.K+Wh.cap)≤(neighbors G w).card)
    (m : ℕ) (hMix : (FixedRawHostWindow.ω G Wh)^m*(2*(Fintype.card V:ℝ))≤1)
    (f : V→ℝ) (hf : ∀ w,0≤f w) :
    let A := ordinalFromCounts (finalHistory n [] a)
    let T := initCanonical (univ : Finset V) Wh.r hr
    let Q := orderedFixedReferenceCounts G T W n [] a
    let L := fun w=>chronologicalOrderedBirths (finalHistory n [] (zipCountLabels n a w))
    pathMean Q (fun w=>∑ i : Fin A.known,f ((L w).getD i.val d))≤
      ((n:ℝ)*(Wh.cap+1))*(oneOrdinalScoreFactor m*((∑ v,f v)/(Fintype.card V:ℝ))) := by
  classical
  let A := ordinalFromCounts (finalHistory n [] a)
  let T := initCanonical (univ : Finset V) Wh.r hr
  let Q := orderedFixedReferenceCounts G T W n [] a
  let L (w : Path (OrderedArrival W V) n) := chronologicalOrderedBirths (finalHistory n [] (zipCountLabels n a w))
  let hA : ordinalInvariant A := ordinal_from_counts_invariant _
  let B := oneOrdinalScoreFactor m*((∑ v,f v)/(Fintype.card V:ℝ))
  have hB : 0≤B := by
    dsimp [B,oneOrdinalScoreFactor]
    exact mul_nonneg (by positivity) (div_nonneg (sum_nonneg (fun x _=>hf x)) (Nat.cast_nonneg _))
  have hOne (i : Fin A.known) : pathMean Q (fun w=>f ((L w).getD i.val d))≤B := by
    let S : Finset (Fin A.known) := {i}
    let j : ↥S := ⟨i,mem_singleton_self _⟩
    have hh := actual_stencil_lifted_score_one_mark (hA:=hA) (m:=m) G Wh T W d [] n a
      (pair_replay_initial_full_host G W d Wh.r Wh.cap hr) (by simpa using hLen) hAct hHalfRoot hHalfChild
      rfl rfl hMix j f hf
    dsimp only at hh
    have hs : S.card=1 := card_singleton i
    rw [hs] at hh
    change pathMean Q (fun w=>f ((L w).getD i.val d)) ≤ _ at hh
    dsimp only [oneOrdinalScoreFactor,B]
    exact hh.trans_eq (by ring)
  have hCap := (actual_empty_count_script_structural_cap Wh.cap n a hAct).2
  have hN : (A.known:ℝ)≤(n:ℝ)*(Wh.cap+1) := by exact_mod_cast hCap
  change pathMean Q (fun w=>∑ i : Fin A.known,f ((L w).getD i.val d)) ≤ _
  unfold pathMean
  simp only [mul_sum]
  rw [sum_comm]
  apply (sum_le_sum (s:=(univ : Finset (Fin A.known))) (fun i _=>hOne i)).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hN hB

#print axioms actual_empty_replay_positive_host_score
end
end JSP960.CriticalQuery.FixedSample
