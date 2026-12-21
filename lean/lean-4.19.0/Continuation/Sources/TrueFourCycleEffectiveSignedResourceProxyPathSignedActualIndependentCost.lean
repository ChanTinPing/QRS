module

public import TrueFourCycleEffectiveSignedResourceProxyPathFixedShortEqualScalar
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedIndependentLength
public import TrueFourCycleEffectiveSignedResourceProxyPathActualBareFull
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset Matrix MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.Actual JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators Topology
noncomputable section

/-- The subtracted copied overlap uses only the shorter occupied wheel
count or the bare long closed roster. No signed mixing estimate is used
for this already nonnegative quantity. -/
theorem effective_proxy_signed_actual_independent_cost {a c v : ℝ}
    (ha : 0<a) (hc : 0≤c) (hv : 0≤v) :
    ∀ᶠ n : ℕ in atTop,∀ (g : Graph) (all : Finset Offer)
      (T : Type) [DecidableEq T] (Γ : Catalog (E:=CutEdge g) (T:=T))
      (K : C(ClockWindow,(CutEdge g×T)→ℝ)) (J s : ℕ),
      let D := lowerCommonD n
      1≤D→∀ hHost : NativeTerminalEndpoint n a all g,
      EffectiveProxyPrivateData Γ (extendMap K) D →
      EffectiveProxyPhysicalOperatorPackage g D n J s (effectiveProxyPrivateClampedRatio Γ K D) →
      ∀ k : ℕ,((k:ℝ)+3)≤c*(1+Real.log (n:ℝ))^2 →
      (k+2<s→effectiveCountOccupiedWheels n k g≤(n:ℝ)^v*(n:ℝ)*D^(k+3)) →
      ∀ U∈Icc 0 (degreeGateNormHorizon D),∀ κ : ℝ,1≤κ→κ^(2*(k+2)+1:ℕ)≤2 →
      ∀ (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)],
        (∀ e t,t∈Icc (0:ℝ) 1 → offLifetimeTail (law e) t≤κ*effectiveProxySafeProfile D t) →
      let t := effectiveLinkPhysicalTime D U
      let hSort : ∀ e∈g.toFinset,e.1<e.2 := fun e he=>hHost.canonical e (List.mem_toFinset.mp he)
      let X (u : GraphVertex g) (x y : effectivePhysicalSpoke g u) :=
        ∑ w : EffectiveProxyOccupiedWordFibre (D:=D) k u x y hSort,
          effectiveProxySignedIndepOverlap (fun _ : Fin (k+2)=>clockMeasure)
            (effectiveLabelPathLifetimes w.val (fun e=>law e.val) (effectiveProxyFullRimLaw g u law)) t t
      (∑ u : GraphVertex g,effectiveOccupiedAbs
        (fun x y=>D*effectivePhysicalLink g u D x y) (X u))≤
        (32*(1+(s:ℝ)*10^s))*(n:ℝ)^(1+v)*D*Real.exp (-U) := by
  classical
  filter_upwards [effective_proxy_actual_bare_full_bound ha hc,eventually_ge_atTop (1:ℕ)] with n hF hn
  intro g all T hTI Γ K J s D hD hHost hPr hOp k hLen hShort U hU κ hκ hPower law hLI hLaw t hSort X
  letI : ∀ e,IsProbabilityMeasure (law e) := hLI
  have hD₀ : 0<D := zero_lt_one.trans_le hD
  let C := 1+(s:ℝ)*10^s
  have hC : 1≤C := le_add_of_nonneg_right (by positivity)
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := zero_lt_one.trans_le hn1
  have hnv : (1:ℝ)≤(n:ℝ)^v := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hn1 hv
  have hV : (Fintype.card (GraphVertex g):ℝ)≤n := by
    let f (u : GraphVertex g) : Fin n :=
      ⟨u.val,effective_physical_graph_vertex_bound n g u hSort hHost.bounded⟩
    have hi : Function.Injective f := fun _ _ h=>Subtype.ext (congrArg Fin.val h)
    exact_mod_cast (Fintype.card_le_of_injective f hi).trans_eq (Fintype.card_fin n)
  have hU₀ := effective_proxy_phase_in_closed_unit hD₀ hU
  have hShort' (hh : k+2<s) :
      effectiveCountOccupiedWheels n k g≤((n:ℝ)^v*(n:ℝ)*D)*D^(k+2) :=
    (hShort hh).trans_eq (by rw [show k+3=k+2+1 by omega,pow_succ];ring)
  have hLong (hh : s≤k+2) (u : GraphVertex g) :=
    hF g all T Γ K J s hD₀ hHost hPr hOp u (k+2) hh (by push_cast; linarith only [hLen])
  have hMain := effective_proxy_signed_independent_length hD hU.1 hU.1 hκ
    n k s hPower hU₀ hU₀ law hLaw hSort
    hHost.bounded hV (4*D*C) ((n:ℝ)^v*n*D)
    (by positivity) hShort' hLong
  have hIf : (if k+2<s then (n:ℝ)^v*n*D else n*(4*D*C)) ≤ 4*C*((n:ℝ)^v*n*D) := by
    split
    · nlinarith only [hC,show 0≤(n:ℝ)^v*n*D by positivity,
        mul_nonneg (sub_nonneg.mpr hC) (show 0≤(n:ℝ)^v*n*D by positivity)]
    · have H := mul_le_mul_of_nonneg_right hnv (show 0≤4*C*(n:ℝ)*D by positivity)
      nlinarith only [H]
  have hInv := effective_proxy_independent_word_inverse_absorbs_endpoint hD hU
  have hInc := mul_le_mul (mul_le_mul_of_nonneg_left hInv (by norm_num : (0:ℝ)≤4)) hIf
    (by split <;> positivity) (by positivity : 0≤4*(2*Real.exp (-U)))
  rw [Real.rpow_add hn0,Real.rpow_one]
  exact hMain.trans (hInc.trans_eq (by ring))

#print axioms effective_proxy_signed_actual_independent_cost
end
end JSP960.TrueFourCycle
