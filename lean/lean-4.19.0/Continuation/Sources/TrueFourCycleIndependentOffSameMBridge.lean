module

public import TrueFourCycleSignedDensityTaylor
public import TrueFourCyclePrefixForecastJensen
public import TrueFourCycleIndependentOffEndpointLedger
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open JSP960.CodegreeMomentAssembly JSP960.BookPrivateCavity JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped BigOperators Topology Classical
noncomputable section

def prefixIndependentOffRaw (n : ℕ) (g : Graph) : ℝ :=
  cycleFold (nativeRimIndependentOff (n:=n) (physicalCompleteOffers n) g (nativePrefixMeanDensity n g))

def prefixIndependentOffRatio (n : ℕ) (g : Graph) : ℝ :=
  prefixIndependentOffRaw n g/(8*nativeC4DensityCapacity n (nativePrefixMeanDensity n g))

def prefixCoupledOffRatio (n : ℕ) (g : Graph) : ℝ :=
  let q := nativePrefixMeanDensity n g
  let T := physicalCompleteOffers n
  (cycleFold (nativeRimAdjacentOff (n:=n) T g q)+
    cycleFold (nativeRimHigherOff (n:=n) T g q))/(8*nativeC4DensityCapacity n q)

theorem native_prefix_off_split (n : ℕ) (g : Graph) :
    prefixNaturalBaseline n g=prefixIndependentOffRatio n g+prefixCoupledOffRatio n g := by
  unfold prefixNaturalBaseline prefixIndependentOffRatio prefixIndependentOffRaw prefixCoupledOffRatio
  dsimp only
  ring

def nativePrefixTrueMarginal (n : ℕ) (g : Graph) (u v : Fin n) : ℝ :=
  if u=v then 0 else
    let T := physicalCompleteOffers n
    mean (suffixLaw T g) (fun r=>bit (decide (edge u.val v.val∈suffixTerminal T g r)))

theorem native_unmasked_rim_marginal_fold (n : ℕ) (g : Graph) (q : ℝ) :
    let T := physicalCompleteOffers n
    cycleFold (fun (a b c d : Fin n)=>
      ∏ j,(suffixMarginal (suffixLaw T g) (terminalRimReadout T g (nativeRimEdges a b c d)) j-q)) =
      cycleFold (cycleWeight (fun u v=>nativePrefixTrueMarginal n g u v-q)) := by
  intro T
  unfold cycleFold
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro c _
  apply sum_congr rfl; intro d _
  by_cases h : distinctCycle a b c d
  · rw [ite_eq_left h,ite_eq_left h]
    obtain ⟨hab,_,had,hbc,_,hcd⟩ := h
    unfold cycleWeight
    dsimp only
    have hMarginal (i : Fin 4) (u v : Fin n) (huv : u ≠ v)
        (hi : nativeRimEdges a b c d i = edge u.val v.val) :
        suffixMarginal (suffixLaw T g) (terminalRimReadout T g (nativeRimEdges a b c d)) i =
          nativePrefixTrueMarginal n g u v := by
      unfold nativePrefixTrueMarginal
      rw [ite_eq_right huv]
      unfold suffixMarginal terminalRimReadout mean
      apply Finset.sum_congr rfl
      intro w _
      apply congrArg (fun e => (suffixLaw T g).weight w * bit e)
      exact Bool.decide_congr (by rw [hi])
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]
    rw [hMarginal 0 a b hab rfl,hMarginal (0 : Fin 3).succ b c hbc rfl,
      hMarginal (0 : Fin 2).succ.succ c d hcd rfl,
      hMarginal (0 : Fin 1).succ.succ.succ d a had.symm rfl]
    ring
  · simp [h]

/-- Ordered fold errors: divide by eight exactly once. -/
theorem native_independent_off_ge_nominal_private
    (n : ℕ) (g : Graph) (Q : Fin n → Fin n → ℝ) (p : ℝ)
    (ec em eo : ℝ) (hC : 0<nativeC4DensityCapacity n (nativePrefixMeanDensity n g))
    (hCenter : cycleFold (cycleWeight (fun a b=>Q a b-p))-ec ≤
      cycleFold (cycleWeight (fun a b=>Q a b-nativePrefixMeanDensity n g)))
    (hMarginal : cycleFold (cycleWeight (fun a b=>Q a b-nativePrefixMeanDensity n g))-em ≤
      cycleFold (cycleWeight (fun a b=>nativePrefixTrueMarginal n g a b-nativePrefixMeanDensity n g)))
    (hMask : cycleFold (cycleWeight (fun a b=>nativePrefixTrueMarginal n g a b-nativePrefixMeanDensity n g))
       -eo≤prefixIndependentOffRaw n g) :
    (cycleFold (cycleWeight (fun a b=>Q a b-p))-ec-em-eo)/
      (8*nativeC4DensityCapacity n (nativePrefixMeanDensity n g)) ≤ prefixIndependentOffRatio n g := by
  unfold prefixIndependentOffRatio
  exact div_le_div_of_nonneg_right (by linarith only [hCenter,hMarginal,hMask]) (by positivity)

def prefixC4OffLowerTail (F : ℕ→Graph→ℝ) (c : ℝ) (n : ℕ) : ℝ :=
  prob (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
    (fun w=>decide (F n (host (physicalCompleteGraph n) w)<c))

theorem prefix_baseline_lower_tail_union (b c : ℝ) (n : ℕ) :
    prefixC4OffLowerTail prefixNaturalBaseline (b+c) n ≤
      prefixC4OffLowerTail prefixIndependentOffRatio b n+prefixC4OffLowerTail prefixCoupledOffRatio c n := by
  unfold prefixC4OffLowerTail prob
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro w hw
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ ((prefixLaw _ _ _).weight_nonneg w hw)
  let g := host (physicalCompleteGraph n) w
  change bit (decide (prefixNaturalBaseline n g<b+c)) ≤
    bit (decide (prefixIndependentOffRatio n g<b))+bit (decide (prefixCoupledOffRatio n g<c))
  rw [native_prefix_off_split]
  by_cases h₁ : prefixIndependentOffRatio n g<b <;>
    by_cases h₂ : prefixCoupledOffRatio n g<c
  · simp [bit,h₁,h₂]; split <;> norm_num
  · simp [bit,h₁,h₂]; split <;> norm_num
  · simp [bit,h₁,h₂]; split <;> norm_num
  · have h : ¬prefixIndependentOffRatio n g+prefixCoupledOffRatio n g<b+c :=
      not_lt_of_ge (add_le_add (le_of_not_gt h₁) (le_of_not_gt h₂))
    simp [bit,h₁,h₂,h]

theorem actual_sameM_of_three_normalized_sectors
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (a b c : ℝ) (hGap : 2<a+b+c)
    (ha : Tendsto (prefixC4OffLowerTail prefixNaturalRestore a) atTop (𝓝 0))
    (hb : Tendsto (prefixC4OffLowerTail prefixIndependentOffRatio b) atTop (𝓝 0))
    (hc : Tendsto (prefixC4OffLowerTail prefixCoupledOffRatio c) atTop (𝓝 0)) :
    Tendsto (fun i=>nativeSameMTV (W i)) atTop (𝓝 1) := by
  apply actual_C4_sameM_of_restore_and_combined_off_lower hInf a (b+c) (by linarith only [hGap]) ha
  have hu := hb.add hc
  rw [add_zero] at hu
  apply squeeze_zero' (Eventually.of_forall (fun n=>by
    unfold prob
    exact sum_nonneg fun w hw=>mul_nonneg ((prefixLaw _ _ _).weight_nonneg w hw)
      (by unfold bit; split <;> norm_num))) _ hu
  exact Eventually.of_forall (prefix_baseline_lower_tail_union b c)

#print axioms native_unmasked_rim_marginal_fold
#print axioms actual_sameM_of_three_normalized_sectors
end
end JSP960.TrueFourCycle
