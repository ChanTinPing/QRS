module

public import TrueFourCycleEffectiveOccupiedClosureIntegral
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem effective_pi_coordinate_marginal {I : Type*} [Fintype I] [DecidableEq I]
    (ν : I→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)] (i : I) (s : Set ℝ) :
    (Measure.pi ν) ((fun f : I→ℝ=>f i) ⁻¹' s)=ν i s := by
  change (Measure.pi ν) (Function.eval i ⁻¹' s)=_
  rw [←Set.univ_pi_update_univ,Measure.pi_pi]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem effective_logical_clock_unit_interval {a b : ℝ} (ha : 0≤a) (hb : b≤1) :
    effectiveClock (Set.Ioc a b) = ENNReal.ofReal (b-a) := by
  change (volume.restrict (Ioc (0:ℝ) 1)) (Ioc a b)=_
  have hs : Ioc a b ⊆ Ioc 0 1 := fun _ hx=>⟨ha.trans_lt hx.1,hx.2.trans hb⟩
  rw [Measure.restrict_apply measurableSet_Ioc,Set.inter_eq_left.mpr hs,Real.volume_Ioc]

/-- A finite private tape may have a sentinel atom at 2. On the
physical window the selected lifetime still has a Lipschitz tail,
because every real pick is one of the original clock coordinates. -/
theorem effective_selected_lifetime_tail_lipschitz {I : Type*} [Fintype I] [DecidableEq I]
    (pool : Finset I) (f : (I→ℝ)→ℝ) (hf : Measurable f)
    (hChoice : ∀ x,f x=2 ∨ ∃ i∈pool, f x=x i) :
    LipschitzOnWith (pool.card : ℝ≥0)
      (offLifetimeTail (Measure.map f (Measure.pi fun _ : I=>effectiveClock))) (Icc (0:ℝ) 1) := by
  let μ := Measure.pi fun _ : I=>effectiveClock
  let ν := Measure.map f μ
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map hf.aemeasurable
  have hAux (a b : ℝ) (ha : 0≤a) (hab : a≤b) (hb : b≤1) :
      |offLifetimeTail ν a-offLifetimeTail ν b|≤(pool.card:ℝ)*(b-a) := by
    have hEq : Ioi a=Ioc a b ∪ Ioi b := by
      ext x
      simp only [Set.mem_Ioi,Set.mem_union,Set.mem_Ioc]
      constructor
      · intro hx
        by_cases h : x≤b
        · exact Or.inl ⟨hx,h⟩
        · exact Or.inr (lt_of_not_ge h)
      · rintro (⟨hx,_⟩|hx)
        · exact hx
        · exact hab.trans_lt hx
    have hDis : Disjoint (Ioc a b) (Ioi b) :=
      Set.disjoint_left.mpr (fun _ hx hy=>not_lt_of_ge hx.2 hy)
    have he : ν (Ioi a)=ν (Ioc a b)+ν (Ioi b) := by
      rw [hEq,measure_union hDis measurableSet_Ioi]
    have hR : offLifetimeTail ν a-offLifetimeTail ν b=(ν (Ioc a b)).toReal := by
      unfold offLifetimeTail
      rw [he,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), add_sub_cancel_right]
    rw [hR,abs_of_nonneg ENNReal.toReal_nonneg]
    have hSub : f ⁻¹' Ioc a b ⊆ ⋃ i∈pool, (fun x : I→ℝ=>x i) ⁻¹' Ioc a b := by
      intro x hx
      have hx' : f x∈Ioc a b := hx
      rcases hChoice x with h|⟨i,hi,h⟩
      · have ht := hx'.2
        rw [h] at ht
        linarith
      · exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,by change x i∈Ioc a b; rwa [h] at hx'⟩⟩
    have hU : ν (Ioc a b) ≤ (pool.card:ℝ≥0∞)*ENNReal.ofReal (b-a) := by
      unfold ν
      rw [Measure.map_apply hf measurableSet_Ioc]
      refine (measure_mono hSub).trans ((measure_biUnion_finset_le _ _).trans_eq ?_)
      simp only [μ,effective_pi_coordinate_marginal,effective_logical_clock_unit_interval ha hb,
        Finset.sum_const,nsmul_eq_mul]
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hU).trans_eq (by
      rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)])
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro a ha b hb
  change dist (offLifetimeTail ν a) (offLifetimeTail ν b)≤(pool.card:ℝ)*dist a b
  rcases le_total a b with h|h
  · rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    exact hAux a b ha.1 h hb.2
  · rw [Real.dist_eq,Real.dist_eq,abs_sub_comm (offLifetimeTail ν a),abs_of_nonneg (sub_nonneg.mpr h)]
    exact hAux b a hb.1 h ha.2

#print axioms effective_selected_lifetime_tail_lipschitz
end
end JSP960.TrueFourCycle
