module

public import TrueFourCycleEffectiveMixedDuplicateIntegrable
public import TrueFourCycleEffectiveMixedDuplicateAssembly
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset Set MeasureTheory
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def effectiveMixedDuplicateSector (F : ℝ→EffectiveEucEnd I)
    (A W : ℝ→Matrix I I ℝ) (K k : ℕ) (U V : ℝ) (long : Bool) :
    ((Fin (k+1)→ℝ)×(Fin (k+1)→ℝ))→Matrix I I ℝ := fun z=>
  let D := effectiveDuplicatePathProduct A W (k+1) z.1 (fun j=>z.2 j.rev)
  let Y := effectiveArmHead F false (K+1) (z.1 0) U*D*(effectiveArmHead F false (K+1) (z.2 0) V)ᵀ
  if long then effectiveArmTotal F false (z.1 0) U*D*(effectiveArmTotal F false (z.2 0) V)ᵀ-Y else Y

set_option maxHeartbeats 1800000 in
theorem effective_mixed_duplicate_sector_integrable
    (F : ℝ→EffectiveEucEnd I) (hF : Continuous F)
    (A W : ℝ→Matrix I I ℝ) (hA : Continuous A) (hW : Continuous W)
    (K k : ℕ) (U V : ℝ) {p : ℝ} (hp : 0≤p) (hNb : ∀ t,‖F t‖≤p)
    (long : Bool) (i j : I) :
    Integrable (fun z=>effectiveMixedDuplicateSector F A W K k U V long z i j)
      ((effectiveOrderedPhaseMeasure (k+1) U).prod (effectiveOrderedPhaseMeasure (k+1) V)) := by
  apply effective_duplicate_ordered_integrable_continuous
  let X := (Fin (k+1)→ℝ)×(Fin (k+1)→ℝ)
  have hRev : Continuous (fun z : X=>(z.1,fun j : Fin (k+1)=>z.2 j.rev)) :=
    continuous_fst.prodMk (continuous_pi (fun j=>(continuous_apply j.rev).comp continuous_snd))
  have hD : Continuous (fun z : X=>effectiveDuplicatePathProduct A W (k+1) z.1 (fun j=>z.2 j.rev)) :=
    (effective_duplicate_path_product_continuous A W hA hW (k+1)).comp hRev
  have ht : Continuous (fun X : Matrix I I ℝ=>Xᵀ) :=
    continuous_pi (fun i=>continuous_pi (fun j=>(continuous_apply i).comp (continuous_apply j)))
  have hE := effective_arm_total_joint_continuous F hF false hp hNb
  have hH := effective_arm_head_joint_continuous F hF false (K+1)
  have hz₁ : Continuous (fun z : X=>(z.1 0,U)) := ((continuous_apply 0).comp continuous_fst).prodMk continuous_const
  have hz₂ : Continuous (fun z : X=>(z.2 0,V)) := ((continuous_apply 0).comp continuous_snd).prodMk continuous_const
  have hC : Continuous (effectiveMixedDuplicateSector F A W K k U V long) := by
    cases long
    · exact ((hH.comp hz₁).mul hD).mul (ht.comp (hH.comp hz₂))
    · exact (((hE.comp hz₁).mul hD).mul (ht.comp (hE.comp hz₂))).sub
        (((hH.comp hz₁).mul hD).mul (ht.comp (hH.comp hz₂)))
  exact (continuous_apply j).comp ((continuous_apply i).comp hC)

def effectiveMixedDuplicateScore (F : ℝ→EffectiveEucEnd I)
    (A W : ℝ→Matrix I I ℝ) (M : Matrix I I ℝ) (K k : ℕ) (U V : ℝ) (long : Bool) : ℝ :=
  effectiveOccupiedAbs M (effectiveEntryIntegral
    ((effectiveOrderedPhaseMeasure (k+1) U).prod (effectiveOrderedPhaseMeasure (k+1) V))
    (effectiveMixedDuplicateSector F A W K k U V long))

set_option maxHeartbeats 1500000 in
theorem effective_mixed_duplicate_finite_occupied
    (F : ℝ→EffectiveEucEnd I) (hF : Continuous F)
    (W : ℝ→Matrix I I ℝ) (hW : Continuous W)
    (K n : ℕ) {p d q U V : ℝ} (hp : 1≤p) (hd : 0≤d) (hq : 0≤q) (hU : 0≤U) (hV : 0≤V)
    (hCorr : (p-1)*(U+V)≤Real.log 2) (hsmall : q*p*U*V≤1/2)
    (hFrow : ∀ t,effectiveTwoMarginals (F t) p)
    (hFlatF : ∀ ts : List ℝ,ts.length=K+1 → ∀ i j,
      |(ts.map (fun t=>effectiveOperatorMatrix (F t))).prod i j|≤d)
    (hFlatW : ∀ ts : List ℝ,ts.length=K+1 → ∀ i j,|(ts.map W).prod i j|≤d)
    (hWlo : ∀ t i j,0≤W t i j) (hWhi : ∀ t i j,|W t i j|≤q)
    (hWr : ∀ t i,rowAbs (W t) i≤p) (hWc : ∀ t j,columnAbs (W t) j≤p)
    (M : Matrix I I ℝ) (hM : ∀ i j,0≤M i j) (hSym : ∀ i j,M i j=M j i) :
    let C := 2*((∑ i,∑ j,M i j)*d)*Real.exp (U+V)
    let B := U^(K+1)/((K+1).factorial:ℝ)+V^(K+1)/((K+1).factorial:ℝ)
    (∑ k ∈ range n,(effectiveMixedDuplicateScore F W W M K k U V true +
        effectiveMixedDuplicateScore F W W M K k U V false)) ≤
      2*(C*B+C)*(q*p*U*V) +
        ∑ k∈range n,if K+1≤k+1 then 0 else effectiveMixedDuplicateScore F W W M K k U V false := by
  intro C B
  let A := fun k=>effectiveMixedDuplicateScore F W W M K k U V true
  let J := fun k=>effectiveMixedDuplicateScore F W W M K k U V false
  have hp₀ : 0≤p := zero_le_one.trans hp
  have hNb : ∀ t,‖F t‖≤p := fun t=>signed_operator_absolute_row_column _ hp₀ (hFrow t).1 (hFrow t).2
  have hI k long i j := effective_mixed_duplicate_sector_integrable F hF W W hW hW K k U V hp₀ hNb long i j
  have hC : 0≤C := by
    have hm : 0≤∑ i,∑ j,M i j := Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>hM i j))
    unfold C
    positivity
  have hB : 0≤B := by unfold B; positivity
  have hA k : A k≤(C*B)*((q*p*U*V)^(k+1)/((k+1).factorial:ℝ)^2) := by
    have h := effective_mixed_occupied_positive_duplicate_long F hF K k hp hd hU hV hCorr hFrow hFlatF
      M hM hSym W W hq hp₀ hWhi hWr hWc (hI k true)
    refine h.trans_eq ?_
    unfold C B
    ring
  have hJ k (hk : K+1≤k+1) : J k≤C*((q*p*U*V)^(k+1)/((k+1).factorial:ℝ)^2) :=
    effective_mixed_occupied_positive_duplicate_middle F hF (K+1) (K+1) k hp hd hU hV hCorr hFrow
      M hM W W hq hWhi hWlo hWr hFlatW hk (hI k false)
  have h := effective_mixed_duplicate_partition_sum (mul_nonneg hC hB) hC (by positivity)
    hsmall (K+1) n A J J hA hJ
  simpa only [ite_self] using h

#print axioms effective_mixed_duplicate_finite_occupied
end
end JSP960.TrueFourCycle

