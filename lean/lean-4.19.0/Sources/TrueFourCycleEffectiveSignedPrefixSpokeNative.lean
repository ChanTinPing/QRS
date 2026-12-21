module

public import TrueFourCycleEffectiveSignedPrefixNativeRim
public import TrueFourCycleEffectiveSignedPrefixCompactTransposed
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset Filter
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open JSP960.BookSingleSurvival.Catalog
open scoped Classical BigOperators Topology
noncomputable section

theorem effective_native_spoke_centre_from_field (g : Graph) (u : GraphVertex g)
    (T : Finset Offer) (hw : ∀ p∈T,Eligible g p) {h : ℝ} (hh : 0<h) :
    let C := physicalCatalog g T hw
    ∀ (τ : CutFace T) (M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T))),
    Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M) →
    let S := degreeGateNormHorizon h
    let θ := fun e=>effectiveCavityPhaseRatio C τ M h S e
    let W := fun t=>effectiveWeightedLink (effectivePhysicalLink g u h)
          (effectivePhysicalArrivalRatio g u θ t) (effectivePhysicalRimRatio g u θ t)
    let F := fun t=>effectiveMatrixCLM (I:=effectivePhysicalSpoke g u) (W t)
    let R := effectiveNativeRimMatrix g u h θ
    let m := fun x : effectivePhysicalSpoke g u=>fun s=>Real.exp (-s)*θ x.1 s
    (∀ e t,1/2≤θ e t ∧ θ e t≤2) →
    (∀ t,effectiveTwoMarginals (F t) 2) →
    Continuous (effectiveNormalizedSpokeCentre R m) ∧
      ∀ z∈Icc 0 S ×ˢ Icc 0 S,
        (∀ j,columnAbs (effectiveNormalizedSpokeCentre R m z) j≤32*Real.exp (min z.1 z.2)) ∧
        ∀ i,rowAbs (effectiveNormalizedSpokeCentre R m z) i≤32*Real.exp (min z.1 z.2) := by
  intro C τ M hM S θ W F R m hθ hW
  have hθc (e) : Continuous (θ e) := effective_cavity_phase_ratio_continuous C τ M h S e
  have hcM (x) : Continuous (m x) :=
    (Real.continuous_exp.comp continuous_neg).mul (hθc x.1)
  have hRc : Continuous R := effective_native_rim_matrix_continuous g u h θ hθc
  refine ⟨effective_normalized_spoke_centre_continuous R m hRc hcM,?_⟩
  intro z hz
  have hR (s) := effective_native_rim_matrix_cap g u h θ s (fun e=>(hθ e s).1) (hW s)
  have hRr (s x) : rowAbs (R s) x≤4 := by simpa only [show (2:ℝ)*2=4 by norm_num] using (hR s).1 x
  have hRc (s y) : columnAbs (R s) y≤4 := by simpa only [show (2:ℝ)*2=4 by norm_num] using (hR s).2 y
  have hMin : min z.1 z.2∈Icc 0 S := ⟨le_min hz.1.1 hz.2.1, (min_le_left _ _).trans hz.1.2⟩
  have hMax : max z.1 z.2∈Icc 0 S := ⟨hz.1.1.trans (le_max_left _ _),max_le hz.1.2 hz.2.2⟩
  have hVal (s) (hs : s∈Icc 0 S) (x) : m x s∈Icc (0:ℝ) 1 :=
    effective_native_survival_phase_model C τ M hM hh hs x.1
  have hExp (x) : m x (max z.1 z.2)≤2*Real.exp (-(max z.1 z.2)) := by
    unfold m
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hθ x.1 _).2 (Real.exp_nonneg _)
  have hO := effective_normalized_spoke_centre_marginals R m z
    (A:=4) (B:=2) (by norm_num) (by norm_num) hRr hRc
    (fun x=>(hVal _ hMax x).1) (fun x=>(hVal _ hMin x).1) (fun x=>(hVal _ hMin x).2) hExp
  rcases hO with ⟨hr,hc⟩
  rw [show (4:ℝ)^2*2=32 by norm_num] at hr hc
  exact ⟨hc,hr⟩

#print axioms effective_native_spoke_centre_from_field
end
end JSP960.TrueFourCycle

