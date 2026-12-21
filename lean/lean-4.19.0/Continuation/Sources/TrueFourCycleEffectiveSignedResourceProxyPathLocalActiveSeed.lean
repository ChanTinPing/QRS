module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedSlotStarChart
public import TrueFourCycleEffectiveSignedResourceProxyPathNativeActiveBranchSum
public import TrueFourCycleEffectiveSignedResourceProxyPathMixedPositiveFibre
public import TrueFourCycleEffectiveSignedResourceProxyPathInducedPositiveEndpointFold
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Filter Matrix MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.FirstMoment (suffixCatalog_eligible)
open JSP960.BookSingleSurvival.Actual JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators Topology
noncomputable section

set_option maxHeartbeats 10000000 in
/-- Fixed-seed version of the actual cone rebase. Keep one occupied
pair rather than summing the absolute field over the whole roster. -/
theorem effective_proxy_native_active_fixed_seed {a v c : ℝ}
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
      1≤D →
      ∃ K : C(ClockWindow,(CutEdge g×CutFace os.toFinset)→ℝ),
      Tendsto Γ.depthMap atTop (𝓝 K) ∧ EffectiveProxyPrivateData Γ (extendMap K) D ∧
      ∀ (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)],
      (∀ e s,s∈Set.Icc (0:ℝ) 1 → offLifetimeTail (law e) s=Γ.survive (extendMap K) e s) →
      ∀ (k : ℕ),3≤k+2→k+2≤2*q→((k+2:ℕ):ℝ)+1≤c*(1+Real.log (n:ℝ))^2 →
      ∀ (hSort : ∀ e∈g.toFinset,e.1<e.2) (_hBound : ∀ e∈g.toFinset,e.2<n)
        (j : Fin 2) (t s C : ℝ),t∈Set.Icc (0:ℝ) 1→s∈Set.Icc (0:ℝ) 1→
        0≤C→(∀ e,offLifetimeTail (law e) s≤C) →
      let T := liveProposals (physicalCompleteOffers n) g
      let L := k+2
      let μ := fun _ : Fin L=>clockMeasure
      let F (u : GraphVertex g) (w : Fin (L+1)→effectivePhysicalSpoke g u) :=
        let ν := effectiveLabelPathLifetimes w (fun i=>law i.val) (effectiveProxyFullRimLaw g u law)
        effectiveProxyPositiveMainBill μ ν t s+effectiveProxyIndepOverlapBill μ ν t s
      ∀ (S : CutFace T) (i : Fin 3),
      ∃ (u : GraphVertex g) (x y : effectivePhysicalSpoke g u),
      |effectiveProxyActualActiveBranch n S.val i j h L t s|≤
        8*C*(∑ w : EffectiveProxyOccupiedWordFibre (D:=D) k u x y hSort,F u w.val) := by
  classical
  filter_upwards [effective_proxy_native_active_fibre_rebase ha haε hv hvε hc,
    effective_proxy_short_trim_scalar_eventually hc] with n hFibre hSmall
  intro r h g hg hGood D os Γ q hD
  obtain ⟨K,hK,hPr,hFibre⟩ := hFibre r h hg hGood hD
  refine ⟨K,hK,hPr,?_⟩
  intro law hLawInst hLaw k hk hkq hkShort hSort hBound j t s C ht hs hC hCtail T L μ F
  let δ := 61481*((n:ℝ)^(-sharedCutEta/2)/Real.sqrt D)
  have hδ : 0≤δ := by unfold δ;positivity
  have hD₀ : 0<D := by linarith
  have h0 : (0:ℝ)∈Set.Icc 0 (degreeGateNormHorizon D) :=
    ⟨le_rfl,(degree_gate_normal_horizon_pos D hD₀).le⟩
  have hTrim : (2*(L:ℝ)+5)*δ≤1/2 := (hSmall L (by linarith only [hkShort]) hD h0).1
  let hw : ∀ j∈T,Eligible g j := fun _ hq=>(mem_filter.mp hq).2
  let ρ (_ : T) (i : Fin 3) := effectiveProxyActualActiveOrientation i (decide (j.val=1))
  let H (u : GraphVertex g) : Matrix (effectivePhysicalSpoke g u) (effectivePhysicalSpoke g u) ℝ :=
    fun a b=>8*C*∑ w : EffectiveProxyOccupiedWordFibre (D:=D) k u a b hSort,F u w.val
  have hFn (u : GraphVertex g) (w : Fin (L+1)→effectivePhysicalSpoke g u) : 0≤F u w := by
    unfold F effectiveProxyPositiveMainBill effectiveProxyIndepOverlapBill
    apply add_nonneg
    · unfold effectiveProxyProbeProbability;positivity
    · dsimp only
      exact sum_nonneg fun i _=>sum_nonneg fun j _=>by split <;> positivity
  have hH (u : GraphVertex g) (a b : effectivePhysicalSpoke g u) : 0≤H u a b := by
    unfold H
    exact mul_nonneg (by positivity) (sum_nonneg fun w _=>hFn u w.val)
  have hComp (S : T) (i : Fin 3) (u : GraphVertex g) (x y : effectivePhysicalSpoke g u)
      (hx : x.val=rawProxyPhysicalIncidence g T hw S (ρ S i 0))
      (hy : y.val=rawProxyPhysicalIncidence g T hw S (ρ S i 1))
      (_hClose : effectivePhysicalLink g u D x y=D⁻¹) :
      |effectiveProxyActualActiveBranch n S.val i j h L t s|≤|H u x y| := by
    let r := nativeGateRootOrder S.val (nativePhysicalRoleSwap i)
    have hRi : Function.Injective r := native_gate_root_order_injective S.val (nativePhysicalRoleSwap i)
    have hx' : x.val.val=(r 0).val := by
      rw [hx]
      unfold rawProxyPhysicalIncidence r nativeGateRootOrder
      rw [show ρ S i 0=nativePhysicalRoleSwap i 0 by
        simp [ρ,effective_proxy_active_orientation_distinguished,nativePhysicalRoleSwap]]
      rfl
    have hy' : y.val.val=(r j.succ).val := by
      rw [hy]
      have hR : ρ S i 1=nativePhysicalRoleSwap i j.succ := by
        fin_cases j <;> simp [ρ,effectiveProxyActualActiveOrientation,swapSecondaryRoot]
      simp only [rawProxyPhysicalIncidence,hR,r,nativeGateRootOrder,Function.comp_apply]
    have hNe : x.val.val≠y.val.val := by
      intro hh
      have hh' := hRi (Subtype.ext (hx'.symm.trans (hh.trans hy')))
      have hn := congrArg Fin.val hh'
      simp only [Fin.val_zero,Fin.val_succ] at hn
      omega
    let P := EffectiveProxyOccupiedWordFibre (D:=D) k u x y hSort
    let ν (p : P) := effectiveLabelPathLifetimes p.val (fun e=>law e.val) (effectiveProxyFullRimLaw g u law)
    let ω := effectiveProxyRimField g u (fun e=>offLifetimeTail (law e)) y x s
    have hω : 0≤ω ∧ ω≤C := by
      unfold ω effectiveProxyRimField
      dsimp only
      constructor <;> split
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
      · exact hCtail _
      · exact hC
    have hA := hFibre law hLaw S.val r hRi (hw S.val S.property) j k hk hkq hkShort
      u x y hx' hy' hSort hBound t s ht hs
    have hCollapsed := effective_proxy_actual_active_branch_collapse n S.val i j h L t s
      hSort hBound u x y hx' hy' hNe
    dsimp only [r] at hA
    dsimp only [L] at hCollapsed
    rw [←hCollapsed] at hA
    have hP := effective_proxy_mixed_positive_fibre μ ν t s _
      ω δ hω.1 hδ hTrim hA
    rw [abs_of_nonneg (hH u x y)]
    exact hP.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hω.2 (by norm_num)) (sum_nonneg fun w _=>hFn u w.val))
  intro S i
  obtain ⟨u,x,y,hx,hy,hClose⟩ := effective_proxy_signed_slot_star_exists g T hw ρ D S i
  exact ⟨u,x,y,(hComp S i u x y hx hy hClose).trans_eq (abs_of_nonneg (hH u x y))⟩

#print axioms effective_proxy_native_active_fixed_seed
end
end JSP960.TrueFourCycle
