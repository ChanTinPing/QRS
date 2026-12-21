module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeGramContraction
public import TrueFourCycleConditionalParts
@[expose] public section

/-! Finite adjacent-sector splice. The full-off covariance can depend
on the fourth label; only the diagonals-absent part is transferred to
the common open-wedge kernel. Distinctness is never restored by
putting a fake diagonal into the actual process. -/
namespace JSP960.TrueFourCycle
open JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival.PrefixMixture
open scoped BigOperators
noncomputable section

def openWedgeFourthLabels {V : Type*} [Fintype V] [DecidableEq V]
    (v a c : V) : Finset V :=
  ((Finset.univ.erase v).erase a).erase c

def chosenFourthSum {V : Type*} [Fintype V] [DecidableEq V]
    (v a c : V) (keep : V→Bool) (f : V→ℝ) : ℝ :=
  ∑ d ∈ openWedgeFourthLabels v a c, if keep d then f d else 0

theorem chosen_fourth_add_complement {V : Type*} [Fintype V] [DecidableEq V]
    (v a c : V) (keep : V→Bool) (f : V→ℝ) :
    chosenFourthSum v a c keep f + chosenFourthSum v a c (fun d=> !keep d) f =
      ∑ d ∈ openWedgeFourthLabels v a c,f d := by
  unfold chosenFourthSum
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun d _=>?_)
  cases h : keep d <;> simp [h]

theorem chosen_fourth_const_mul {V : Type*} [Fintype V] [DecidableEq V]
    (v a c : V) (keep : V→Bool) (f : V→ℝ) (z : ℝ) :
    chosenFourthSum v a c keep (fun d=>z*f d)=z*chosenFourthSum v a c keep f := by
  unfold chosenFourthSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun d _=>?_)
  cases h : keep d <;> simp [h]

theorem abs_chosen_fourth_le {V : Type*} [Fintype V] [DecidableEq V]
    (v a c : V) (keep : V→Bool) (f : V→ℝ) :
    |chosenFourthSum v a c keep f|≤∑ d ∈ openWedgeFourthLabels v a c,|f d| := by
  unfold chosenFourthSum
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (fun d _=>?_))
  cases h : keep d <;> simp [h,abs_nonneg]

set_option maxHeartbeats 2000000 in
theorem adjacent_grouped_bridge
    {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    (B : V→V→ℝ) (hDiag : ∀ x,B x x=0)
    (v a c : I→V) (hvA : ∀ i,v i≠a i) (hvC : ∀ i,v i≠c i) (haC : ∀ i,a i≠c i)
    (keep : I→V→Bool) (off : I→V→ℝ) (J K : I→ℝ)
    (C ρ τ : ℝ)
    (hAgree : ∀ i d,d∈openWedgeFourthLabels (v i) (a i) (c i) → keep i d=true → off i d=J i)
    (hPass : ∀ i,(∑ d∈openWedgeFourthLabels (v i) (a i) (c i),|B (c i) d*B d (a i)|)≤C)
    (hGram : ∀ i,|(∑ d,B (c i) d*B d (a i))|≤ρ)
    (hAnchor : ∀ i,|B (c i) (v i)*B (v i) (a i)|≤τ) :
    |∑ i,∑ d∈openWedgeFourthLabels (v i) (a i) (c i),off i d*(B (c i) d*B d (a i))|≤
      C*(∑ i,|J i-K i|)+(ρ+τ)*(∑ i,|K i|)+
      (∑ i,∑ d∈openWedgeFourthLabels (v i) (a i) (c i),
        if keep i d then 0 else (|off i d|+|K i|) * |B (c i) d*B d (a i)|) := by
  classical
  let P (i : I) (d : V) := B (c i) d*B d (a i)
  let target : ℝ := ∑ i,∑ d∈openWedgeFourthLabels (v i) (a i) (c i),off i d*P i d
  let forward : ℝ := ∑ i,K i*openWedgeDistinctFourth B (v i) (a i) (c i)
  let residue : ℝ := ∑ i,∑ d∈openWedgeFourthLabels (v i) (a i) (c i),
    if keep i d then 0 else (|off i d|+|K i|) * |P i d|
  have hPoint (i : I) :
      |∑ d∈openWedgeFourthLabels (v i) (a i) (c i),(off i d-K i)*P i d|≤
        C * |J i-K i| + ∑ d∈openWedgeFourthLabels (v i) (a i) (c i),
          if keep i d then 0 else (|off i d|+|K i|) * |P i d| := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    calc
      (∑ d∈openWedgeFourthLabels (v i) (a i) (c i),|(off i d-K i)*P i d|)
          ≤ ∑ d∈openWedgeFourthLabels (v i) (a i) (c i),
            (|J i-K i| * |P i d| +
              (if keep i d then 0 else (|off i d|+|K i|) * |P i d|)) := by
        refine Finset.sum_le_sum (fun d hd=>?_)
        cases h : keep i d
        · rw [abs_mul]
          simp only [h,Bool.false_eq_true,if_false]
          exact (mul_le_mul_of_nonneg_right (abs_sub _ _) (abs_nonneg _)).trans
            (le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
        · simp [h,hAgree i d hd h,abs_mul]
      _ = |J i-K i| * (∑ d∈openWedgeFourthLabels (v i) (a i) (c i),|P i d|)+
           (∑ d∈openWedgeFourthLabels (v i) (a i) (c i),
             if keep i d then 0 else (|off i d|+|K i|) * |P i d|) := by
        rw [Finset.sum_add_distrib,Finset.mul_sum]
      _ ≤ _ := by
        rw [mul_comm C]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (hPass i) (abs_nonneg _)) _
  have hDiff : |target-forward|≤C*(∑ i,|J i-K i|)+residue := by
    have hDF : target-forward =
        ∑ i,∑ d∈openWedgeFourthLabels (v i) (a i) (c i),(off i d-K i)*P i d := by
      unfold target forward openWedgeDistinctFourth
      rw [←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      change (∑ d∈openWedgeFourthLabels (v i) (a i) (c i),off i d*P i d)-
        K i*(∑ d∈openWedgeFourthLabels (v i) (a i) (c i),P i d)=_
      rw [Finset.mul_sum,←Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun d _=>by ring)
    rw [hDF]
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (fun i _=>hPoint i)).trans ?_)
    rw [Finset.sum_add_distrib,←Finset.mul_sum]
  have hMain : |forward|≤(ρ+τ)*(∑ i,|K i|) :=
    open_wedge_grouped_signed_gram_bound B hDiag v a c hvA hvC haC K ρ τ hGram hAnchor
  change |target|≤C*(∑ i,|J i-K i|)+(ρ+τ)*(∑ i,|K i|)+residue
  calc
    |target|=|(target-forward)+forward| := by rw [sub_add_cancel]
    _ ≤|target-forward|+|forward| := abs_add_le _ _
    _ ≤ _ := by linarith only [hDiff,hMain]

/-- Uniform annealed transfer at a deterministic wedge index, followed
by the complete sum. No conditioning on the selected host or on its
post-exploration good event is used. -/
theorem adjacent_annealed_roster_transfer
    {W I : Type*} [Fintype I] (Q : OutcomeLaw W) (J K : W→I→ℝ)
    (ε : ℝ) (h : ∀ i,mean Q (fun w=>|J w i-K w i|)≤ε) :
    mean Q (fun w=>∑ i,|J w i-K w i|)≤(Fintype.card I:ℝ)*ε := by
  unfold mean at h ⊢
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>h i)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using hh

end
end JSP960.TrueFourCycle
