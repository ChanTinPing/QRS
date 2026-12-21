module

public import TrueFourCycleEffectiveMixedDuplicateMiddleAE
public import TrueFourCycleEffectiveMixedPositiveOccupiedDuplicate
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Set MeasureTheory Finset
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 1600000 in
/-- Both outer arms are short; the fixed positive block lies inside the duplicated middle. -/
theorem effective_mixed_occupied_positive_duplicate_middle
    (F : ℝ→EffectiveEucEnd I) (hF : Continuous F) (K L k : ℕ)
    {p d U V : ℝ} (hp : 1≤p) (hd : 0≤d) (hU : 0≤U) (hV : 0≤V)
    (hCorr : (p-1)*(U+V)≤Real.log 2)
    (hFrow : ∀ t,effectiveTwoMarginals (F t) p)
    (M : Matrix I I ℝ) (hM : ∀ i j,0≤M i j)
    (A W : ℝ→Matrix I I ℝ) {q : ℝ} (hq : 0≤q)
    (hA : ∀ t i j,|A t i j|≤q)
    (hW : ∀ t i j,0≤W t i j) (hWr : ∀ t i,rowAbs (W t) i≤p)
    (hFlat : ∀ ts : List ℝ,ts.length=L → ∀ i j,|(ts.map W).prod i j|≤d)
    (hLen : L≤k+1) :
    let μ := (effectiveOrderedPhaseMeasure (k+1) U).prod (effectiveOrderedPhaseMeasure (k+1) V)
    let D := fun z : (Fin (k+1)→ℝ)×(Fin (k+1)→ℝ) =>
      effectiveDuplicatePathProduct A W (k+1) z.1 (fun j=>z.2 j.rev)
    let f := fun z=>effectiveArmHead F false K (z.1 0) U*D z*(effectiveArmHead F false K (z.2 0) V)ᵀ
    (∀ i j,Integrable (fun z=>f z i j) μ) →
    effectiveOccupiedAbs M (effectiveEntryIntegral μ f) ≤
      2*((∑ i,∑ j,M i j)*d)*Real.exp (U+V)*
        ((q*p*U*V)^(k+1)/((k+1).factorial:ℝ)^2) := by
  intro μ D f hI
  let X := (Fin (k+1)→ℝ)×(Fin (k+1)→ℝ)
  let L₀ := fun z : X=>effectiveArmHead F false K (z.1 0) U
  let R₀ := fun z : X=>(effectiveArmHead F false K (z.2 0) V)ᵀ
  have hp₀ : 0≤p := zero_le_one.trans hp
  have hLR : ∀ᵐ z : X ∂μ,(∀ i,rowAbs (L₀ z) i≤Real.exp (p*U)) ∧
      ∀ j,columnAbs (R₀ z) j≤Real.exp (p*V) := by
    filter_upwards [effective_duplicate_two_order_support k U V] with z hz
    constructor
    · intro i
      refine ((effective_growth_head_marginals_left F hF K hp₀ hz.2.1 hFrow).1 i).trans ?_
      exact Real.exp_monotone (mul_le_mul_of_nonneg_left (sub_le_self _ hz.1) hp₀)
    · intro j
      change rowAbs (effectiveArmHead F false K (z.2 0) V) j≤ _
      refine ((effective_growth_head_marginals_left F hF K hp₀ hz.2.2.2 hFrow).1 j).trans ?_
      exact Real.exp_monotone (mul_le_mul_of_nonneg_left (sub_le_self _ hz.2.2.1) hp₀)
  have h := effective_duplicate_long_occupied_integral_ae A W L (k+1)
    hp hq hd (Real.exp_nonneg (p*U)) hU hV hA hW hWr hFlat hLen M hM L₀ R₀ hLR hI
  have he : Real.exp (p*U)*Real.exp (p*V)≤2*Real.exp (U+V) := by
    rw [←Real.exp_add,←Real.exp_log (by norm_num : (0:ℝ)<2),←Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith only [hCorr])
  have hc : 0≤(∑ i,∑ j,M i j)*d := mul_nonneg
    (Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>hM i j))) hd
  refine h.trans ?_
  convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hc)
    (by positivity : 0≤(q*p*U*V)^(k+1)/((k+1).factorial:ℝ)^2) using 1 <;> ring

#print axioms effective_mixed_occupied_positive_duplicate_middle
end
end JSP960.TrueFourCycle

