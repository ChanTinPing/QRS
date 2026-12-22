module

public import TrueFourCycleEffectiveSignedResourceProxyPathHomogeneousJointFactorial
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 7000000 in
/-- Each independent one-sided probe pays exactly its own prefix
of squared lifetime densities; the unvisited complement is not
charged a spurious density or a factorial. -/
theorem effective_proxy_homogeneous_left_product_bound
    {L k : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (m : Fin L→ℝ) (t : ℝ) :
    effectiveLeftMarkWeight (fun _=>ν) k t m≤
      if EffectiveOrderedMarkPrefix m k t then
        ∏ j∈(univ : Finset (Fin L)).filter (fun j=>j.val<k),(offLifetimeTail ν (m j))^2
      else 0 := by
  classical
  let B := (univ : Finset (Fin L)).filter (fun j=>j.val<k)
  let Q j := offLifetimeTail ν (m j)
  let T := fun i : EffectivePathLifeKey L=>effectiveDeadlineTail ν (effectiveLeftDeadline m k t i)
  have hT : ∀ i,0≤T i ∧ T i≤1 := fun _=>effective_deadline_tail_bounds _ _
  have hQ (j : Fin L) : 0≤Q j := ENNReal.toReal_nonneg
  have hR (j : Fin L) (hj : j∈B) : T (.inr j)=Q j := by
    unfold T Q
    rw [effectiveLeftDeadline,ite_eq_left (mem_filter.mp hj).2]
    rfl
  have hA (j : Fin L) (hj : j∈B) : T (.inl j.succ)=Q j := by
    unfold T Q
    rw [effective_proxy_coarse_left_arrival_deadline m t j (mem_filter.mp hj).2]
    rfl
  have hArrival : (∏ i : Fin (L+1),T (.inl i))≤∏ j∈B,Q j := by
    calc
      _ = (∏ i∈(univ : Finset (Fin (L+1)))\B.image Fin.succ,T (.inl i))*
          (∏ i∈B.image Fin.succ,T (.inl i)) := (prod_sdiff (subset_univ _)).symm
      _ ≤ 1*(∏ i∈B.image Fin.succ,T (.inl i)) := mul_le_mul_of_nonneg_right
        (prod_le_one₀ (fun i _=>(hT (.inl i)).1) (fun i _=>(hT (.inl i)).2))
        (prod_nonneg (fun i _=>(hT (.inl i)).1))
      _ = _ := by
        rw [one_mul,prod_image]
        · exact prod_congr rfl hA
        · exact (show Function.Injective (Fin.succ : Fin L→Fin (L+1)) by
            intro i j h
            exact Fin.ext (by have h' := congrArg Fin.val h; simpa using h')).injOn
  have hRim : (∏ j : Fin L,T (.inr j))≤∏ j∈B,Q j := by
    calc
      _ = (∏ j∈(univ : Finset (Fin L))\B,T (.inr j))*(∏ j∈B,T (.inr j)) :=
        (prod_sdiff (subset_univ _)).symm
      _ ≤ 1*(∏ j∈B,T (.inr j)) := mul_le_mul_of_nonneg_right
        (prod_le_one₀ (fun i _=>(hT (.inr i)).1) (fun i _=>(hT (.inr i)).2))
        (prod_nonneg (fun i _=>(hT (.inr i)).1))
      _ = _ := by rw [one_mul]; exact prod_congr rfl hR
  have hAll : (∏ i,T i)≤∏ j∈B,(Q j)^2 := by
    rw [Fintype.prod_sum_type]
    refine (mul_le_mul hArrival hRim (prod_nonneg (fun i _=>(hT (.inr i)).1))
      (prod_nonneg (fun i _=>hQ i))).trans_eq ?_
    simp only [sq,prod_mul_distrib]
  unfold effectiveLeftMarkWeight
  split <;> rename_i H
  · simpa only [ite_eq_left H] using hAll
  · simp only [le_refl]

/-- Right-only reading is the full reflection of the same
homogeneous marginal product, not a new set of physical types. -/
theorem effective_proxy_homogeneous_right_weight_reflect
    {L : ℕ} (ν : Measure ℝ) (m : Fin L→ℝ) (l : ℕ) (s : ℝ) :
    effectiveRightMarkWeight (fun _=>ν) l s m=
      effectiveLeftMarkWeight (fun _=>ν) l s (fun j=>m j.rev) := by
  classical
  let e : EffectivePathLifeKey L≃EffectivePathLifeKey L :=
    ⟨effectivePathLifeRev,effectivePathLifeRev,effective_path_life_rev_rev,effective_path_life_rev_rev⟩
  unfold effectiveRightMarkWeight effectiveLeftMarkWeight
  split <;> rename_i H
  · change (∏ i,effectiveDeadlineTail ν (effectiveLeftDeadline (fun j=>m j.rev) l s (e i)))=_
    exact e.prod_comp (fun i=>effectiveDeadlineTail ν (effectiveLeftDeadline (fun j=>m j.rev) l s i))
  · rfl

#print axioms effective_proxy_homogeneous_left_product_bound
end
end JSP960.TrueFourCycle
