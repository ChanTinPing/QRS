module

public import TrueFourCycleEffectiveDysonFactorialTwoSided
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecificLimits.Normed
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set intervalIntegral
noncomputable section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

def effectiveOrderedEvolution (right : Bool) (a : ℝ) (F : ℝ→A) : ℝ→A :=
  fun t => ∑' j, orderedLinkDyson right a F (fun _=>1) j t

theorem effective_ordered_dyson_summable
    (right : Bool) (a : ℝ) (F : ℝ→A) (hF : Continuous F)
    {C : ℝ} (hC : 0≤C) (hFb : ∀ t, ‖F t‖≤C) (t : ℝ) :
    Summable (fun j=>orderedLinkDyson right a F (fun _=>1) j t) := by
  refine Summable.of_norm_bounded (g := fun j=>‖(1:A)‖*((C*|t-a|)^j/(j.factorial:ℝ)))
    ((Real.summable_pow_div_factorial (C*|t-a|)).mul_left _) ?_
  intro j
  simpa only [mul_pow, mul_div_assoc, mul_assoc] using effective_ordered_dyson_factorial right a F
    (fun _=>1) hF continuous_const hC hFb (fun _=>le_rfl : ∀ t : ℝ, ‖(1:A)‖≤‖(1:A)‖) j t

theorem effective_ordered_dyson_succ_deriv
    (right : Bool) (a : ℝ) (F f : ℝ→A) (hF : Continuous F) (hf : Continuous f)
    (j : ℕ) (t : ℝ) :
    HasDerivAt (orderedLinkDyson right a F f (j+1))
      (if right then -(orderedLinkDyson right a F f j t*F t)
       else -(F t*orderedLinkDyson right a F f j t)) t := by
  let g := orderedLinkDyson right a F f j
  have hg := orderedLinkDyson_continuous right a F f hF hf j
  let V := fun s=>if right then -(g s*F s) else -(F s*g s)
  have hV : Continuous V := by
    cases right
    · change Continuous (-(F * g))
      exact (hF.mul hg).neg
    · change Continuous (-(g * F))
      exact (hg.mul hF).neg
  exact integral_hasDerivAt_right (hV.intervalIntegrable a t)
    hV.stronglyMeasurable.stronglyMeasurableAtFilter hV.continuousAt

omit [CompleteSpace A] in
theorem effective_ordered_evolution_at_start (right : Bool) (a : ℝ) (F : ℝ→A) :
    effectiveOrderedEvolution right a F a=1 := by
  unfold effectiveOrderedEvolution
  rw [tsum_eq_single 0]
  · rfl
  · intro j hj
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [orderedLinkDyson,orderedLinkVolterra]

theorem effective_ordered_evolution_deriv
    (right : Bool) (a : ℝ) (F : ℝ→A) (hF : Continuous F)
    {C : ℝ} (hC : 0≤C) (hFb : ∀ t, ‖F t‖≤C) (t : ℝ) :
    HasDerivAt (effectiveOrderedEvolution right a F)
      (if right then -(effectiveOrderedEvolution right a F t*F t)
       else -(F t*effectiveOrderedEvolution right a F t)) t := by
  let G := fun k => orderedLinkDyson right a F (fun _=>1) k
  let D : ℕ→ℝ→A := fun k=>match k with
    | 0 => fun _=>0
    | j+1 => fun s=> if right then -(G j s*F s) else -(F s*G j s)
  let r := |t-a|+1
  let U := Ioo (a-r) (a+r)
  let u : ℕ→ℝ := fun k=>match k with
    | 0 => 0
    | j+1 => C*‖(1:A)‖*(C*r)^j/(j.factorial:ℝ)
  have hRad : ∀ s∈U, |s-a|≤r := by
    intro s hs
    exact abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have ht : t∈U := by
    refine ⟨?_,?_⟩
    · dsimp [r]; linarith [neg_abs_le (t-a)]
    · dsimp [r]; linarith [le_abs_self (t-a)]
  have ha : a∈U := by
    have hr : 0<r := by dsimp [r]; positivity
    exact ⟨by linarith,by linarith⟩
  have hu : Summable u := by
    apply (summable_nat_add_iff 1).mp
    simpa only [u, mul_div_assoc] using
      (Real.summable_pow_div_factorial (C*r)).mul_left (C*‖(1:A)‖)
  have hD : ∀ k s, HasDerivAt (G k) (D k s) s := by
    intro k s
    cases k
    · exact hasDerivAt_const _ _
    · exact effective_ordered_dyson_succ_deriv right a F _ hF continuous_const _ _
  have hDb : ∀ k s, s∈U → ‖D k s‖≤u k := by
    intro k s hs
    cases k with
    | zero => simp [D,u]
    | succ j =>
      have h1 : ‖D (j+1) s‖≤C*‖G j s‖ := by
        cases right
        · simpa [D] using (norm_mul_le (F s) (G j s)).trans
            (mul_le_mul_of_nonneg_right (hFb s) (norm_nonneg _))
        · simpa [D,mul_comm] using (norm_mul_le (G j s) (F s)).trans
            (mul_le_mul_of_nonneg_left (hFb s) (norm_nonneg _))
      have hG := effective_ordered_dyson_factorial right a F (fun _ => (1:A))
        hF continuous_const hC hFb (fun _=>le_rfl) j s
      calc
        _ ≤ C*(‖(1:A)‖*C^j*|s-a|^j/(j.factorial:ℝ)) :=
          h1.trans (mul_le_mul_of_nonneg_left hG hC)
        _ ≤ C*(‖(1:A)‖*C^j*r^j/(j.factorial:ℝ)) := by
          gcongr
          exact hRad s hs
        _ = _ := by simp only [u,mul_pow]; ring
  have hS (s : ℝ) : Summable (fun j=>G j s) :=
    effective_ordered_dyson_summable right a F hF hC hFb s
  have hDer := hasDerivAt_tsum_of_isPreconnected hu
    (show IsOpen U from isOpen_Ioo) (show IsPreconnected U from (convex_Ioo _ _).isPreconnected)
    (fun k s _=>hD k s) hDb ha (hS a) ht
  have hDS : Summable (fun j=>D j t) :=
    Summable.of_norm_bounded hu (fun j => hDb j t ht)
  have hSumD : (∑' j,D j t)=
      (if right then -(effectiveOrderedEvolution right a F t*F t)
       else -(F t*effectiveOrderedEvolution right a F t)) := by
    rw [hDS.tsum_eq_zero_add]
    simp only [D,zero_add,effectiveOrderedEvolution]
    cases right
    · simp only [Bool.false_eq_true,ite_false,tsum_neg]
      rw [(hS t).tsum_mul_left]
    · simp only [ite_true,tsum_neg]
      rw [(hS t).tsum_mul_right]
  rw [← hSumD]
  exact hDer

#print axioms effective_ordered_evolution_deriv
end
end JSP960.TrueFourCycle
