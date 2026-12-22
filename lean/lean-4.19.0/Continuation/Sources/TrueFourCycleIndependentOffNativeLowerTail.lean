module

public import TrueFourCycleIndependentOffNativeJoin
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Set Finset
open scoped Topology Classical
noncomputable section

def independentOffNominalScore {n : ℕ} (Q : Fin n→Fin n→ℝ) (p : ℝ) : ℝ :=
  cycleFold (cycleWeight (fun a b=>Q a b-p))

def independentOffForecastGood (n : ℕ) (w : PrefixTrace (lowerCommonSteps n))
    (Q : Fin n→Fin n→ℝ) (p M : ℝ) : Prop :=
  let g := host (physicalCompleteGraph n) w
  let q := nativePrefixMeanDensity n g
  (-M ≤ independentOffNominalScore Q p) ∧
    (independentOffNominalScore Q p - M ≤ independentOffNominalScore Q q) ∧
    independentOffNominalScore Q q - M ≤ independentOffNominalScore (nativePrefixTrueMarginal n g) q

/-- The true independent-sector lower tail. The only forecast comparison
input is a joint good event for three named inequalities, not a fabricated
pointwise rate. The literal mask debt is provided by the actual rank theorem. -/
theorem independent_off_native_lower_tail_of_forecast
    (Q : ∀ n, PrefixTrace (lowerCommonSteps n)→Fin n→Fin n→ℝ)
    (p : ℕ→ℝ)
    (hForecast : ∀ δ>0, Tendsto (fun n=>prob
      (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=>decide (¬independentOffForecastGood n w (Q n w) (p n) (δ*(n:ℝ)^(3/2:ℝ)))))
      atTop (𝓝 0))
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (prefixC4OffLowerTail prefixIndependentOffRatio (-ε)) atTop (𝓝 0) := by
  let δ : ℝ := ε/1024
  have hδ : 0<δ := div_pos hε (by norm_num)
  let D (n : ℕ) := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
  let hostN (n : ℕ) := fun w : PrefixTrace (lowerCommonSteps n) => host (physicalCompleteGraph n) w
  let B (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) : Bool :=
    decide (¬independentOffForecastGood n w (Q n w) (p n) (δ*(n:ℝ)^(3/2:ℝ)))
  let F (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) : Bool :=
    !higherOffActualForecastGood n (hostN n w)
  let R (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) : Bool :=
    decide (δ*(n:ℝ)^(3/2:ℝ) <
      nativeDirectLiteralProductDebt n (nativePrefixMeanDensity n (hostN n w)) w)
  have hB : Tendsto (fun n=>prob (D n) (B n)) atTop (𝓝 0) := hForecast δ hδ
  have hR : Tendsto (fun n=>prob (D n) (R n)) atTop (𝓝 0) :=
    independent_off_direct_qH_debt_small δ hδ
  have hNonneg (n : ℕ) (f : PrefixTrace (lowerCommonSteps n) → Bool) : 0 ≤ prob (D n) f := by
    unfold prob
    apply Finset.sum_nonneg
    intro w hw
    refine mul_nonneg ((D n).weight_nonneg w hw) ?_
    unfold bit
    split <;> norm_num
  have hF : Tendsto (fun n=>prob (D n) (F n)) atTop (𝓝 0) := by
    have hTail := ((tendsto_rpow_neg_atTop (show 0<(1:ℝ) by norm_num)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)).const_mul 2
    rw [mul_zero] at hTail
    refine squeeze_zero' (Filter.Eventually.of_forall (fun n => hNonneg n (F n))) ?_ hTail
    filter_upwards [eventually_higher_off_forecast_gate_tail 2 (by norm_num)] with n h
    simpa only [D,F,hostN,Function.comp_def,show -((2:ℝ)-1) = -1 by norm_num] using h
  have hLimit := (hB.add hF).add hR
  simp only [add_zero] at hLimit
  let Bad (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) : Bool :=
    decide (prefixIndependentOffRatio n (hostN n w) < -ε)
  change Tendsto (fun n => prob (D n) (Bad n)) atTop (𝓝 0)
  refine squeeze_zero' (Filter.Eventually.of_forall (fun n => hNonneg n (Bad n))) ?_ hLimit
  filter_upwards [eventually_higher_off_native_density_and_capacity,eventually_ge_atTop (1:ℕ)]
    with n hCap hn
  apply le_trans _ ((finite_prob_or_bound (D n) (fun w=>B n w || F n w) (R n)).trans
    (add_le_add_left (finite_prob_or_bound (D n) (B n) (F n)) _))
  apply prob_mono_on
  intro w hw hbad
  by_contra ht
  have hfN : higherOffActualForecastGood n (hostN n w)=true := by
    by_cases h : higherOffActualForecastGood n (hostN n w)=true
    · exact h
    · simp [F,show higherOffActualForecastGood n (hostN n w)=false from Bool.eq_false_iff.mpr h] at ht
  have hParts : independentOffForecastGood n w (Q n w) (p n) (δ*(n:ℝ)^(3/2:ℝ)) := by
    by_contra h
    simp [B,h] at ht
  have hMask : nativeDirectLiteralProductDebt n (nativePrefixMeanDensity n (hostN n w)) w≤
      δ*(n:ℝ)^(3/2:ℝ) := by
    by_contra h
    simp [R,lt_of_not_ge h] at ht
  have hCanon := actual_accepted_prefix_host_canonical (physicalCompleteGraph n) w
    (fun e he=>(completeInitial_mem n e.1 e.2).mp he |>.1)
  have hC := (hCap _ hCanon hfN).2.2
  have hN : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hCP : 0<8*nativeC4DensityCapacity n (nativePrefixMeanDensity n (hostN n w)) :=
    (by positivity : 0<(1/256:ℝ)*(n:ℝ)^(3/2:ℝ)).trans_le hC
  obtain ⟨hJ,hCenter,hMarg⟩ := hParts
  have hh := independent_off_three_debts_lower_fixed n w (Q n w) (p n)
    (-(δ*(n:ℝ)^(3/2:ℝ))) (δ*(n:ℝ)^(3/2:ℝ)) (δ*(n:ℝ)^(3/2:ℝ))
    (δ*(n:ℝ)^(3/2:ℝ)) hCP hJ hCenter hMarg hMask
  have hh' : -ε≤prefixIndependentOffRatio n (hostN n w) := by
    apply le_trans _ hh
    apply (le_div_iff₀ hCP).mpr
    have hb := mul_le_mul_of_nonpos_left hC (show -ε≤0 by linarith)
    dsimp [δ] at hb ⊢
    nlinarith only [hb]
  exact (not_lt_of_ge hh') (of_decide_eq_true hbad)

#print axioms independent_off_native_lower_tail_of_forecast
end
end JSP960.TrueFourCycle
