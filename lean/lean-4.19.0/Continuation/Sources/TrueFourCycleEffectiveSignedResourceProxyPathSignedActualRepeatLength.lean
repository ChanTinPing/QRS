module

public import TrueFourCycleEffectiveSignedResourceProxyPathFixedShortEqualScalar
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedRepeatEndpoint
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedSelectedPhysicalWord
public import TrueFourCycleEffectiveSignedResourceProxyPathActualBareRepeat
public import TrueFourCycleEffectivePhysicalStarGeometry
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Filter Matrix MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.Actual JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators Topology
noncomputable section

/-- The actual whole-anchor repeated-label bill for a selected long
fixed length. One long loop flattens and the other fixed return step
pays D⁻¹ while retaining the real closing mask. -/
theorem effective_proxy_signed_actual_repeat_length {a c : ℝ} (ha : 0<a) (hc : 0≤c) :
    ∀ᶠ n : ℕ in atTop,∀ (g : Graph) (all : Finset Offer)
      (T : Type) [DecidableEq T] (Γ : Catalog (E:=CutEdge g) (T:=T))
      (K : C(ClockWindow,(CutEdge g×T)→ℝ)) (J s : ℕ),
      let D := lowerCommonD n
      1≤D→NativeTerminalEndpoint n a all g→
      EffectiveProxyPrivateData Γ (extendMap K) D →
      EffectiveProxyPhysicalOperatorPackage g D n J s (effectiveProxyPrivateClampedRatio Γ K D) →
      ∀ L : ℕ,0<L→2*s≤L+1→(L:ℝ)+1≤c*(1+Real.log (n:ℝ))^2 →
      ∀ U∈Icc 0 (degreeGateNormHorizon D),∀ κ : ℝ,1≤κ→κ^(2*L+1:ℕ)≤2 →
      ∀ (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)],
        (∀ e t,t∈Icc (0:ℝ) 1 → offLifetimeTail (law e) t≤κ*effectiveProxySafeProfile D t) →
      ∀ (A : Finset (Fin (L+1))) (B : Finset (Fin L)),
      let t := effectiveLinkPhysicalTime D U
      let F (u : GraphVertex g) (w : Fin (L+1)→effectivePhysicalSpoke g u) :=
        let μ := fun _ : Fin L=>clockMeasure
        let ν := effectiveLabelPathLifetimes w (fun e=>law e.val) (effectiveProxyFullRimLaw g u law)
        (∑ i∈A,effectiveProxySignedSpokePiece μ ν t t i)+
          (∑ j∈B,effectiveProxySignedFacePiece μ ν t t j)
      let H := (((L+1:ℕ):ℝ)*(2*(U+U+U*U))+(L:ℝ)*(2*min U U)+4*D⁻¹)
      (∑ u : GraphVertex g,∑ x : effectivePhysicalSpoke g u,∑ y : effectivePhysicalSpoke g u,
        (D*effectivePhysicalLink g u D y x)*
        (∑ w : {w : Fin (L+1)→effectivePhysicalSpoke g u // w 0=x ∧ w (Fin.last L)=y},
          if ¬Function.Injective w.val then |F u w.val| else 0))≤
        ((n:ℝ)*H*((L:ℝ)+1)^2*(4*(1+(s:ℝ)*10^s)))*D*Real.exp (-U) := by
  classical
  filter_upwards [effective_proxy_actual_bare_repeat_bound ha hc] with n hBare
  intro g all T hTI Γ K J s D hD hHost hPr hOp L hL hSL hCut U hU κ hκ hPower law hLawI hLaw A B t F H
  letI : ∀ e,IsProbabilityMeasure (law e) := hLawI
  have hD₀ : 0<D := zero_lt_one.trans_le hD
  have hH : 0≤H := by
    unfold H
    have := hU.1
    have := le_min hU.1 hU.1
    positivity
  let R := ((L:ℝ)+1)^2*(2*(1+(s:ℝ)*10^s))
  have hR : 0≤R := by unfold R;positivity
  have hV : (Fintype.card (GraphVertex g):ℝ)≤n := by
    have hSort : ∀ e∈g.toFinset,e.1<e.2 := fun e he=>hHost.canonical e (List.mem_toFinset.mp he)
    let f (u : GraphVertex g) : Fin n :=
      ⟨u.val,effective_physical_graph_vertex_bound n g u hSort hHost.bounded⟩
    have hi : Function.Injective f := fun _ _ h=>Subtype.ext (congrArg Fin.val h)
    exact_mod_cast (Fintype.card_le_of_injective f hi).trans_eq (Fintype.card_fin n)
  have hInv := effective_proxy_independent_word_inverse_absorbs_endpoint hD hU
  have hInv' := mul_le_mul_of_nonneg_left hInv hD₀.le
  rw [mul_inv_cancel₀ hD₀.ne'] at hInv'
  calc
    _ ≤ ∑ _ : GraphVertex g,H*R := by
      refine sum_le_sum fun u _=>effective_proxy_signed_repeat_endpoint u hD₀ L (F u) H R hH ?_ ?_ ?_
      · intro w
        exact (effective_proxy_signed_selected_physical_word u hD hU hκ hL hPower law hLaw w A B).2.1
      · intro w hw
        exact (effective_proxy_signed_selected_physical_word u hD hU hκ hL hPower law hLaw w A B).2.2 hw
      · exact hBare g all T Γ K J s hD₀ hHost hPr hOp u L hSL hCut
    _ = (Fintype.card (GraphVertex g):ℝ)*(H*R) := by simp only [sum_const,card_univ,nsmul_eq_mul]
    _ ≤ (n:ℝ)*(H*R) := mul_le_mul_of_nonneg_right hV (mul_nonneg hH hR)
    _ ≤ ((n:ℝ)*(H*R))*(D*(2*Real.exp (-U))) := by
      have h0 : 0≤(n:ℝ)*(H*R) := by positivity
      exact (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hInv' h0)
    _ = _ := by unfold R;ring

#print axioms effective_proxy_signed_actual_repeat_length
end
end JSP960.TrueFourCycle
