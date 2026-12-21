module

public import TrueFourCycleEffectiveSignedResourceProxyPathHomogeneousArrivalAssign
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 9000000 in
/-- At most one arrival survival is missing from the full product
of squared homogeneous lives when the two probe ranks cover the
core. The larger clock order is still present in the original
indicator. This is a positive bound, not a signed replacement. -/
theorem effective_proxy_homogeneous_joint_product_bound
    {L k l : ℕ} (hCover : L≤k+l) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (m : Fin L→ℝ) (t s q₀ : ℝ) (hq₀ : 0≤q₀)
    (hLow : ∀ j,q₀≤offLifetimeTail ν (m j)) (hq₁ : q₀≤1) :
    q₀*effectiveJointMarkWeight (fun _=>ν) k l t s m ≤
      if EffectiveOrderedMarkPrefix m k t ∧ EffectiveOrderedMarkPrefix (fun i=>m i.rev) l s
      then ∏ j : Fin L,(offLifetimeTail ν (m j))^2
      else 0 := by
  classical
  let T (i : EffectivePathLifeKey L) :=
    effectiveDeadlineTail ν (effectiveDeadlineMerge
      (effectiveLeftDeadline m k t i) (effectiveRightDeadline m l s i))
  let Q j := offLifetimeTail ν (m j)
  let S := (univ : Finset (Fin L)).filter (fun j=>j.val≠k)
  let A := effectiveProxyCoarseArrival (L:=L) k
  have hT : ∀ i,0≤T i ∧ T i≤1 := fun i=>effective_deadline_tail_bounds _ _
  have hQ : ∀ j,0≤Q j := fun _=>ENNReal.toReal_nonneg
  have hAt (i : EffectivePathLifeKey L) (j : Fin L)
      (h : effectiveLeftDeadline m k t i=some (m j) ∨
        effectiveRightDeadline m l s i=some (m j)) : T i≤Q j := by
    unfold T
    rw [effective_deadline_tail_merge_min]
    rcases h with hh|hh
    · rw [hh]
      exact min_le_left _ _
    · rw [hh]
      exact min_le_right _ _
  have hRim (j : Fin L) : T (.inr j)≤Q j :=
    hAt _ j (effective_proxy_coarse_rim_arrival_covered m t s j hCover).1
  have hArr (j : Fin L) : T (.inl (A j))≤Q j :=
    hAt _ j (effective_proxy_coarse_rim_arrival_covered m t s j hCover).2
  have hInj : Set.InjOn A ↑S := by
    intro a ha b hb h
    exact effective_proxy_coarse_arrival_injective (k:=k) ((mem_filter.mp ha).2)
      ((mem_filter.mp hb).2) h
  have hSpoke :
      (∏ i : Fin (L+1),T (.inl i))≤∏ j∈S,Q j := by
    calc
      _ = (∏ i∈(univ : Finset (Fin (L+1)))\S.image A,T (.inl i))*
          (∏ i∈S.image A,T (.inl i)) := (prod_sdiff (subset_univ _)).symm
      _ ≤ 1*(∏ i∈S.image A,T (.inl i)) := mul_le_mul_of_nonneg_right
        (prod_le_one (fun i _=>(hT (.inl i)).1) (fun i _=>(hT (.inl i)).2))
        (prod_nonneg (fun i _=>(hT (.inl i)).1))
      _ = ∏ j∈S,T (.inl (A j)) := by rw [one_mul,prod_image hInj]
      _ ≤ _ := prod_le_prod (fun j _=>(hT (.inl (A j))).1) (fun j _=>hArr j)
  have hTail : q₀≤∏ j∈(univ : Finset (Fin L))\S,Q j := by
    have hCard : ((univ : Finset (Fin L))\S).card≤1 := by
      apply card_le_one.mpr
      intro i hi j hj
      have hi' : i.val=k := by simpa [S] using hi
      have hj' : j.val=k := by simpa [S] using hj
      exact Fin.ext (hi'.trans hj'.symm)
    calc
      _ ≤ q₀^((univ : Finset (Fin L))\S).card := by
        have hC : ((univ : Finset (Fin L))\S).card=0∨
            ((univ : Finset (Fin L))\S).card=1 := by omega
        rcases hC with h|h <;> simp [h,hq₁]
      _ = ∏ _j∈(univ : Finset (Fin L))\S,q₀ := by rw [prod_const]
      _ ≤ _ := prod_le_prod (fun _ _=>hq₀) (fun j _=>hLow j)
  have hAll : q₀*(∏ i,T i)≤∏ j : Fin L,(Q j)^2 := by
    rw [Fintype.prod_sum_type]
    calc
      _ ≤ q₀*((∏ j∈S,Q j)*(∏ j,Q j)) := mul_le_mul_of_nonneg_left
        (mul_le_mul hSpoke (prod_le_prod (fun j _=>(hT (.inr j)).1) (fun j _=>hRim j))
          (prod_nonneg fun j _=>(hT (.inr j)).1) (prod_nonneg fun j _=>hQ j)) hq₀
      _ ≤ _ := by
        have hProd : 0 ≤ (∏ j∈S,Q j)*(∏ j,Q j) :=
          mul_nonneg (prod_nonneg fun j _=>hQ j) (prod_nonneg fun j _=>hQ j)
        have h' := mul_le_mul_of_nonneg_right hTail hProd
        calc
          _ ≤ ((∏ j∈(univ : Finset (Fin L))\S,Q j)*(∏ j∈S,Q j))*(∏ j,Q j) := by
            simpa only [mul_assoc] using h'
          _ = _ := by
            rw [prod_sdiff (subset_univ S),←prod_mul_distrib]
            simp only [sq]
  unfold effectiveJointMarkWeight
  split <;> rename_i H
  · simpa only [if_pos H] using hAll
  · simp only [if_neg H,mul_zero,le_refl]

#print axioms effective_proxy_homogeneous_joint_product_bound
end
end JSP960.TrueFourCycle
