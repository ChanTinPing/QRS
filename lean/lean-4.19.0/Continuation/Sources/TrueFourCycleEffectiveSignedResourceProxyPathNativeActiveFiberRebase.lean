module

public import TrueFourCycleEffectiveSignedResourceProxyPathNativeFiberRebaseFold
public import TrueFourCycleEffectiveSignedResourceProxyPathActualShortTrimRelative
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.BookSingleSurvival.Actual
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.FirstMoment (suffixCatalog_eligible)
open scoped Classical BigOperators Topology
noncomputable section

set_option maxHeartbeats 8500000 in
/-- At a literal accepted prefix, replace a whole fixed-length
opposite-root fibre by the same occupied common-law signed score.
The passive resource is the same physical closing edge for all
terms, so it multiplies *outside* the signed sum. -/
theorem effective_proxy_native_active_fibre_rebase {a v c : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) (hc : 0≤c) :
    ∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ h : PrefixTrace (lowerCommonSteps n),
      let g := host (physicalCompleteGraph n) h
      degreeGateStrongPrefix n r a (lowerCommonSteps n) g →
      traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h →
      let D := lowerCommonD n
      let os := suffixCatalog (physicalCompleteOffers n) g
      let Γ := physicalCatalog g os.toFinset (fun _ hq=>suffixCatalog_eligible _ _ _ hq)
      let q := nativeTerminalDepth n
      let δ := 61481*((n:ℝ)^(-sharedCutEta/2)/Real.sqrt D)
      1≤D →
      ∃ K : C(ClockWindow,(CutEdge g×CutFace os.toFinset)→ℝ),
        Tendsto Γ.depthMap atTop (𝓝 K) ∧ EffectiveProxyPrivateData Γ (extendMap K) D ∧
        ∀ (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)],
        (∀ e s,s∈Icc (0:ℝ) 1 → offLifetimeTail (law e) s=Γ.survive (extendMap K) e s) →
        ∀ (T : Offer) (roots : Fin 3→{e // e∈faceEdges T}),
          Function.Injective roots → Eligible g T →
        ∀ (j : Fin 2) (k : ℕ),3≤k+2 → k+2≤2*q →
          ((k+2:ℕ):ℝ)+1≤c*(1+Real.log (n:ℝ))^2 →
        ∀ (u : GraphVertex g) (x y : effectivePhysicalSpoke g u),
          x.val.val=(roots 0).val → y.val.val=(roots j.succ).val →
        ∀ (hSort : ∀ e∈g.toFinset,e.1<e.2) (_hBound : ∀ e∈g.toFinset,e.2<n),
        ∀ t s,t∈Icc (0:ℝ) 1 → s∈Icc (0:ℝ) 1 →
        let I := effectivePhysicalSpoke g u
        let P := EffectiveProxyOccupiedWordFibre (D:=D) k u x y hSort
        let L := k+2
        let μ := fun _ : Fin L=>clockMeasure
        let ν (p : P) := effectiveLabelPathLifetimes p.val (fun e : I=>law e.val)
          (effectiveProxyFullRimLaw g u law)
        let e := effectiveProxyRimField g u (fun p=>offLifetimeTail (law p)) y x s
        let ε := 2*(Fintype.card (EffectivePathLifeKey L):ℝ)*δ
        let α := (1+δ)*(ε*(1+δ)+2*δ)+δ
        let β := (1+δ)*(ε*(2+ε))+δ
        |(∑ xs∈nativeBoundedConeWords n L,if (OwnedMarkedCore.cone u.val L xs).valid T g (roots 0).val ∧
            coneSpoke u.val xs (Fin.last L)=(roots j.succ).val
          then nativeConeCanonicalEffectiveCell n T u.val xs roots ![t,s,s] h else 0)-
          e*(∑ p : P,effectiveProxyPathCovariance μ (ν p) t s)|≤
            ∑ p : P,e*(α*effectiveProxyPositiveMainBill μ (ν p) t s+
              β*effectiveProxyIndepOverlapBill μ (ν p) t s) := by
  classical
  filter_upwards [effective_proxy_actual_short_path_rebase_relative ha haε hv hvε hc]
    with n hN
  intro r h g hg hGood D os Γ q δ hD
  obtain ⟨K,hK,hPr,hField⟩ := hN r h hg hGood hD
  refine ⟨K,hK,hPr,?_⟩
  intro law hLawInst hLaw T roots hInj hT j k hk hDepth hShort u x y hx hy hSort hBound t s ht hs
    I P L μ ν e ε α β
  have hxE : x.val.val∈faceEdges T := by rw [hx]; exact (roots 0).property
  have hyE : y.val.val∈faceEdges T := by rw [hy]; exact (roots j.succ).property
  have hNe : x.val.val≠y.val.val := by
    intro he
    have hp := hInj (Subtype.ext (hx.symm.trans (he.trans hy)))
    have hq := congrArg Fin.val hp
    simp only [Fin.val_zero,Fin.val_succ] at hq
    omega
  have hD₀ : 0<D := by linarith
  obtain ⟨ψ,hψ⟩ := effective_proxy_exact_occupied_pair_equiv hD₀ hSort hBound hk hDepth
    u x y T (effective_proxy_occupied_pair_face_verts hSort T u x y hxE hyE hNe)
  rw [←hx,←hy]
  apply effective_proxy_native_seed_fibre_rebase_fold hD₀ hSort hBound hk hDepth u x y hxE hyE hNe
  intro p
  let xs := effectiveProxyStarRecover g u hSort p.val
  have hpV : (OwnedMarkedCore.cone u.val L xs).valid T g (roots 0).val := by
    unfold xs
    rw [←hψ p,←hx]
    exact (ψ p).property.1
  have hCal := (effective_proxy_native_cone_horizon_abi roots u.val xs t s).1
  have hUnit (i : Fin 3) : (![t,s,s] : Fin 3→ℝ) i∈Icc (0:ℝ) 1 := by
    fin_cases i <;> assumption
  obtain ⟨cfg,hcfg,htcfg,he⟩ := hField law hLaw T L u.val xs roots ![t,s,s] hT hpV hShort
    (hCal.symm ▸ hUnit) u rfl p.val (fun _=>rfl)
  have hTail := (effective_proxy_native_cfg_port_chart cfg u rfl p.val (fun _=>rfl)
    (fun e=>offLifetimeTail (law e))).2.2 (by omega : 0<L) s
  rw [p.property.1,p.property.2.1] at hTail
  have hTail' : offLifetimeTail (law cfg.e₂) s=e := hTail
  dsimp only at he
  rw [hCal] at he
  simpa [ν,μ,L,ε,α,β,hTail'] using he

#print axioms effective_proxy_native_active_fibre_rebase
end
end JSP960.TrueFourCycle
