module

public import CriticalQueryLiftedScoreMean
public import CriticalQueryLiftedBoundedMGF
@[expose] public section

/-! Actual signed row fluctuations on the proposed lifted reference. The
scale is the height-field bound times the prescribed discovery cap;
no control on genuine-history frequencies is imported into the lift. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem positive_arrival_in_uniform_slice (B : Finset V) (m : ℕ) (hm : m≤B.card)
    (z : Arrival (V:=V))
    (hz : 0<(mapLaw (retainedSliceLaw B m hm) (fun C=>some (.inl C))).mass z) :
    ∃ C∈B.powersetCard m, z=some (.inl C) := by
  classical
  by_contra h
  have hZero (C : Finset V) :
      (if some (Sum.inl C : Finset V⊕V)=z then (retainedSliceLaw B m hm).mass C else 0)=0 := by
    by_cases hC : C∈B.powersetCard m
    · have he : ¬some (Sum.inl C : Finset V⊕V)=z := fun hEq=>h ⟨C,hC,hEq.symm⟩
      rw [ite_eq_right he]
    · have hAny : (retainedSliceLaw B m hm).mass C=0 := by
        change (if C∈B.powersetCard m then 1/((B.powersetCard m).card:ℝ) else 0)=0
        rw [ite_eq_right hC]
      rw [hAny]
      split <;> rfl
  change 0<(∑ C : Finset V,if some (Sum.inl C : Finset V⊕V)=z
    then (retainedSliceLaw B m hm).mass C else 0) at hz
  simp only [hZero,sum_const_zero,lt_self_iff_false] at hz

theorem lifted_physical_pop_score_support
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : ℕ) (x : V) (U : Finset V) (k : ℕ) (hk : k≤U.card)
    (Q : FiniteLaw (IntegerAction W)) (f : V→ℝ) (b : ℝ) (C : ℕ)
    (hb : 0≤b) (hf : ∀ x, |f x|≤b)
    (hCap : (hostHits G x U).card≤W+2)
    (hQ : ∀ a, 0<Q.mass a →countFits (hostHits G x U) U k a ∧ eventTagCount a≤C)
    (z : IntegerAction W×Arrival (V:=V))
    (hz : 0<(outputLift (integerTaggedArrivalLaw G W (.pop x U k hk)) Q none).mass z) :
    |scoreSum f (retainedPayload z.2)|≤(C:ℝ)*b := by
  change 0<Q.mass z.1*(fiberUpdate _ _ _).mass z.2 at hz
  have hQz := pos_of_mul_pos_left hz ((fiberUpdate
    (integerTaggedArrivalLaw G W (.pop x U k hk)) none z.1).nonneg z.2)
  have hfz := pos_of_mul_pos_right hz (Q.nonneg z.1)
  obtain ⟨⟨m,hm,hmB,hmk,hR⟩,hmC⟩ := hQ z.1 hQz
  rw [hm,integer_child_fiber_physical G W x U k hk m hCap hmB hmk hR] at hfz
  rw [hm] at hmC
  obtain ⟨A,hA,hzA⟩:=positive_arrival_in_uniform_slice _ _ _ _ hfz
  rw [hzA]
  change |scoreSum f A|≤(C:ℝ)*b
  exact (score_sum_abs f b hf A).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (mem_powersetCard.mp hA).2.trans_le (show m.val≤C from hmC)) hb)

theorem lifted_physical_pop_signed_mgf
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : ℕ) (x : V) (U : Finset V) (k : ℕ) (hk : k≤U.card)
    (Q : FiniteLaw (IntegerAction W)) (f : V→ℝ) (b θ : ℝ) (C : ℕ)
    (hb : 0≤b) (hf : ∀ x, |f x|≤b)
    (hCap : (hostHits G x U).card≤W+2)
    (hQ : ∀ a, 0<Q.mass a →countFits (hostHits G x U) U k a ∧ eventTagCount a≤C)
    (hθ : |θ| * (2*((C:ℝ)*b))≤1) :
    let B := hostHits G x U
    pathMean (outputLift (integerTaggedArrivalLaw G W (.pop x U k hk)) Q none)
      (fun z=>Real.exp (θ*(scoreSum f (retainedPayload z.2)-
        (liftedPrescribedCountMean Q/B.card)*scoreSum f B))) ≤
      Real.exp (4*θ^2*((C:ℝ)*b)^2) := by
  dsimp only
  rw [←lifted_physical_pop_score_mean G W x U k hk Q f hCap (fun a ha=>(hQ a ha).1)]
  apply pathMean_bounded_centered_exp
  · exact lifted_physical_pop_score_support G W x U k hk Q f b C hb hf hCap hQ
  · exact hθ

#print axioms lifted_physical_pop_signed_mgf
end
end JSP960.CriticalQuery.FixedSample

