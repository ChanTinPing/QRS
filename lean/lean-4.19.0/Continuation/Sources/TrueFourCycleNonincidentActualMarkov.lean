module

public import TrueFourCycleNonincidentAggregateLimit
public import TrueFourCycleNativeTerminalGuardProbability
public import BookJointSurvivalCanonicalFailure
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookPrivateCavity Filter
open scoped BigOperators Topology Classical
open JSP960.BookJointSurvival.Timeline
noncomputable section

theorem eventual_nonincident_bad_prefix_cost (a : ℝ) (ha : 0≤a) :
    ∀ᶠ n : ℕ in atTop,
      prob (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
        (fun h=>!decide (traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h))≤(n:ℝ)^(-a) := by
  classical
  filter_upwards [eventually_native_c4_strong_bad a ha] with n hA
  rw [←rank_accepted_prefix_probability _ _ _ (completeInitial_nodup n)]
  exact hA

theorem guarded_nonincident_finite_markov {X : Type*}
    (Q : OutcomeLaw X) (good : X→Prop) (d : X→ℝ) (b : ℝ) (hb : 0<b)
    (hd : ∀ x∈Q.outcomes,0≤d x) :
    prob Q (fun x=>decide (b<d x)) ≤
      prob Q (fun x=>!decide (good x)) +
      (∑ x∈Q.outcomes,Q.weight x*(if good x then d x else 0))/b := by
  classical
  unfold prob
  rw [Finset.sum_div,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  have hW := Q.weight_nonneg x hx
  have hD := hd x hx
  by_cases hg : good x
  · by_cases hB : b<d x
    · have hBD := (le_div_iff₀ hb).mpr (mul_le_mul_of_nonneg_left hB.le hW)
      simpa [hg,hB,bit] using hBD
    · simpa [hg,hB,bit] using div_nonneg (mul_nonneg hW hD) hb.le
  · by_cases hB : b<d x <;> simp [hg,hB,bit,hW]

/-- Final unconditioning: Markov uses the actual bad-prefix probability,
not a renormalized accepted-prefix law. The expected nonincident score
may include the factor two for recovering the *difference* of clips. -/
theorem actual_nonincident_rim_error_tendsto
    (d : ∀ n,PrefixTrace (lowerCommonSteps n)→ℝ) (C ε : ℝ)
    (_hC : 0≤C) (hε : 0<ε)
    (hNonneg : ∀ n h,0≤d n h)
    (hBound : ∀ᶠ n : ℕ in atTop,
      let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
      (∑ h∈Q.outcomes,Q.weight h*
        (if traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h then d n h else 0))≤
        C*((n:ℝ)^(71/50:ℝ)+(n:ℝ)^(-12:ℝ))) :
    Tendsto (fun n : ℕ=>
      prob (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
        (fun h=>decide (ε*(n:ℝ)^(3/2:ℝ)<d n h))) atTop (𝓝 0) := by
  classical
  have hCast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hT₀ := (tendsto_rpow_neg_atTop (show 0<(1:ℝ) by norm_num)).comp hCast
  have hT₁ := (tendsto_rpow_neg_atTop (show 0<(2/25:ℝ) by norm_num)).comp hCast
  have hT₂ := (tendsto_rpow_neg_atTop (show 0<(27/2:ℝ) by norm_num)).comp hCast
  have hUp : Tendsto (fun n : ℕ=>(n:ℝ)^(-1:ℝ)+(C/ε)*
      ((n:ℝ)^(-2/25:ℝ)+(n:ℝ)^(-27/2:ℝ))) atTop (𝓝 0) := by
    convert hT₀.add ((hT₁.add hT₂).const_mul (C/ε)) using 1 <;> norm_num
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp
  · apply Filter.Eventually.of_forall
    intro n
    unfold prob
    apply Finset.sum_nonneg
    intro h hh
    apply mul_nonneg ((prefixLaw _ _ _).weight_nonneg h hh)
    unfold bit
    split <;> norm_num
  · filter_upwards [hBound,eventual_nonincident_bad_prefix_cost 1 (by norm_num),
      eventually_ge_atTop (1:ℕ)] with n hB hBad hn
    have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
    let b := ε*(n:ℝ)^(3/2:ℝ)
    have hb : 0<b := mul_pos hε (Real.rpow_pos_of_pos hn0 _)
    calc
      _ ≤ _ := guarded_nonincident_finite_markov Q
        (traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n)) (d n) b hb (fun h _=>hNonneg n h)
      _ ≤ (n:ℝ)^(-1:ℝ)+(C*((n:ℝ)^(71/50:ℝ)+(n:ℝ)^(-12:ℝ)))/b :=
        add_le_add hBad (div_le_div_of_nonneg_right hB hb.le)
      _ = _ := by
        unfold b
        have hp : (n:ℝ)^(3/2:ℝ)≠0 := (Real.rpow_pos_of_pos hn0 _).ne'
        rw [show (C*((n:ℝ)^(71/50:ℝ)+(n:ℝ)^(-12:ℝ)))/(ε*(n:ℝ)^(3/2:ℝ)) =
          (C/ε)*(((n:ℝ)^(71/50:ℝ)+(n:ℝ)^(-12:ℝ))/(n:ℝ)^(3/2:ℝ)) by
          field_simp [hε.ne',hp]]
        rw [add_div,←Real.rpow_sub hn0,←Real.rpow_sub hn0]
        norm_num

end
end JSP960.TrueFourCycle
