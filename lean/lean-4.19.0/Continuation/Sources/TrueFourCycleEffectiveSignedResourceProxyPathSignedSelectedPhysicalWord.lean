module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedShortSectorBound
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedCovariancePieces
public import TrueFourCycleEffectiveSignedResourceProxyPathMissingRimPhysicalSectors
public import TrueFourCycleEffectiveSignedResourceProxyPathMixedPhysicalWordBill
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators
noncomputable section

/-- The retained signed selector works inside one physical word.
It gives the short Q-saving and the positive long correction
amplitude separately, and detects a missing rim before either
correction is summed across endpoints. -/
theorem effective_proxy_signed_selected_physical_word
    {g : Graph} (v : GraphVertex g) {D u κ : ℝ}
    (hD : 1≤D) (hu : u∈Icc 0 (degreeGateNormHorizon D)) (hκ : 1≤κ)
    {L : ℕ} (hL : 0<L) (hκL : κ^(2*L+1:ℕ)≤2)
    (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)]
    (hQ : ∀ e t,t∈Icc (0:ℝ) 1 → offLifetimeTail (law e) t≤κ*effectiveProxySafeProfile D t)
    (w : Fin (L+1)→effectivePhysicalSpoke g v)
    (A : Finset (Fin (L+1))) (B : Finset (Fin L)) :
    let t := effectiveLinkPhysicalTime D u
    let μ := fun _ : Fin L=>clockMeasure
    let ν := effectiveLabelPathLifetimes w (fun e=>law e.val) (effectiveProxyFullRimLaw g v law)
    let F := (∑ k∈A,effectiveProxySignedSpokePiece μ ν t t k)+
      (∑ j∈B,effectiveProxySignedFacePiece μ ν t t j)
    (|F|≤(2*(2*(L:ℝ)+1)*u^L+8)*Real.exp (-u)*(D⁻¹)^L) ∧
    (|F|≤(((L+1:ℕ):ℝ)*(2*(u+u+u*u))+(L:ℝ)*(2*min u u)+4*D⁻¹)*(D⁻¹)^L) ∧
    ((∃ j : Fin L,effectivePhysicalLink g v D (w j.castSucc) (w j.succ)=0)→F=0) := by
  classical
  intro t μ ν F
  have hD₀ : 0<D := zero_lt_one.trans_le hD
  have ht : t∈Icc (0:ℝ) 1 := effective_proxy_phase_in_closed_unit hD₀ hu
  have hν := effective_proxy_full_rim_path_calibrated v hD₀ hκ law hQ w
  have hI : 0≤effectiveProxyIndepOverlapBill μ ν t t := by
    unfold effectiveProxyIndepOverlapBill
    dsimp only
    exact sum_nonneg fun i _=>sum_nonneg fun j _=>by split <;> positivity
  have hMain : |F|≤effectiveProxyPositiveMainBill μ ν t t := by
    unfold F effectiveProxySignedSpokePiece effectiveProxySignedFacePiece
    rw [←mul_sum,←mul_sum]
    exact effective_proxy_short_signed_selected_sector_bill μ ν t t A B
  constructor
  · exact hMain.trans ((le_add_of_nonneg_right hI).trans
      (effective_proxy_fixed_short_equal_word_positive hL ν hD hu hκ hκL ht hν))
  constructor
  · have H := (effective_proxy_mixed_physical_word_bill v hD hu.1 hu.1 hκ L hL hκL ht ht law hQ w).1
    exact hMain.trans ((le_add_of_nonneg_right hI).trans ((le_abs_self _).trans H))
  · intro hMiss
    have hG := effective_proxy_missing_rim_physical_sectors g v hD₀.ne' law μ
      ((iid_clock_coordinates_unit (I:=Fin L)).mono (fun _ h i=>(h i).1.le)) t t w hMiss
    unfold F effectiveProxySignedSpokePiece effectiveProxySignedFacePiece
    refine Eq.trans (congrArg₂ (· + ·) ?_ ?_) (zero_add (0:ℝ))
    · exact sum_eq_zero fun k _ => (congrArg (fun x => (-1:ℝ)^L*x) (hG.1 k)).trans (mul_zero _)
    · exact sum_eq_zero fun j _ => (congrArg (fun x => (-1:ℝ)^(L+1)*x) (hG.2 j)).trans (mul_zero _)

#print axioms effective_proxy_signed_selected_physical_word
end
end JSP960.TrueFourCycle
