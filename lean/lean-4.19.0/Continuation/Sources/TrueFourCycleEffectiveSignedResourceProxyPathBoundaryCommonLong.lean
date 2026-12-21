module

public import TrueFourCycleEffectiveSignedResourceProxyPathBoundaryCentreRegular
public import TrueFourCycleEffectiveSignedResourceProxyPathBoundarySubsetIntegral
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset Set MeasureTheory
open scoped BigOperators Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 5000000 in
theorem effective_proxy_boundary_common_long_cap
    (W R : ℝ→Matrix I I ℝ) (hW : Continuous W) (hR : Continuous R)
    (hW0 : ∀ z i j,0≤W z i j)
    (m : I→Measure ℝ) [∀ i,IsProbabilityMeasure (m i)]
    (hM : ∀ i,Continuous (offLifetimeTail (m i)))
    (φ : ℝ→ℝ) (hφ : Continuous φ) (s : ℝ)
    (hLife : ∀ i,0<offLifetimeTail (m i) s)
    (M : Matrix I I ℝ) (hMask : ∀ i j,0≤M i j)
    (K : ℕ) (len : Finset ℕ) (hLong : ∀ p∈len,K+1≤p)
    {U b d c : ℝ} (hU : 0≤U) (hb : 1≤b) (hd : 0≤d) (hc : 0≤c)
    (hCorr : (b-1)*U≤Real.log 2)
    (hRC : ∀ z∈Icc 0 U,(∀ i j,0≤R z i j)∧∀ j,columnAbs (R z) j≤c) :
    let F := fun z=> -(effectiveMatrixCLM (I:=I) (W z))
    let H := effectiveProxyBoundaryNormalizedCentre R m φ s
    (∀ z,effectiveTwoMarginals (F z) b) →
    (∀ ts : List ℝ,ts.length=K+1 → ∀ i j,
      |(ts.map (fun t=>effectiveOperatorMatrix (F t))).prod i j|≤d) →
    effectiveOccupiedAbs M (∑ p∈len,effectiveEntryIntegral (volume.restrict (Icc (0:ℝ) U))
      (fun z=>effectiveOperatorMatrix (orderedLinkDyson false z F (fun _=>1) p U)*H z)) ≤
      2*((∑ i,∑ j,M i j)*d*c)*(U^(K+1)/((K+1).factorial:ℝ))*U*Real.exp U := by
  intro F H hFrow hFlat
  have hb0 : 0≤b := zero_le_one.trans hb
  have hF : Continuous F := (effective_matrix_clm_continuous.comp hW).neg
  have hFcap (z) : ‖F z‖≤b :=
    signed_operator_absolute_row_column _ hb0 (hFrow z).1 (hFrow z).2
  have hH : Continuous H := effective_proxy_boundary_center_continuous R m φ s hR hφ hM
  have hH0 (z : ℝ) (hz : z∈Icc 0 U) : ∀ i j,0≤H z i j :=
    effective_proxy_boundary_center_nonneg R m φ s z hLife (hRC z hz).1
  have hHC (z : ℝ) (hz : z∈Icc 0 U) : ∀ j,columnAbs (H z) j≤c*Real.exp z :=
    effective_proxy_boundary_center_column R m φ s z c hLife (hRC z hz).2
  exact (effective_proxy_boundary_long_subset_integral W hW hW0 H hH hH0
    M hMask len K hLong hb0 hFcap).trans
    (effective_proxy_boundary_occupied_long F hF K hb hU hd hc hCorr hFrow hFlat M hMask H hH hHC)

#print axioms effective_proxy_boundary_common_long_cap
end
end JSP960.TrueFourCycle
