module

-- Source-only: drop the dummy passive reader before transporting to common lifetimes.
public import TrueFourCycleOpenWedgeCanonicalCell
public import TrueFourCycleOpenWedgePortRelativeRebase
public import TrueFourCycleEffectiveCovarianceSectors
public import TrueFourCycleEffectiveSignedEventCovariance
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookSingleSurvival.PrefixMixture
open scoped Classical BigOperators
noncomputable section

theorem adjacent_passive_cone_eq_active_covariance {L : ℕ}
    (μ : Fin L→Measure ℝ) (ν : EffectivePathLifeKey L→Measure ℝ)
    [∀ k,IsProbabilityMeasure (μ k)] [∀ j,IsProbabilityMeasure (ν j)]
    (ρ : Measure ℝ) (t s u : ℝ) (hρ : offLifetimeTail ρ u=1) :
    let P := (Measure.pi μ).prod (Measure.pi ν)
    effectivePassiveConeMoment μ ν ρ t s u =
      (∫ x,effectivePathLeftRead t x*effectivePathRightRead s x ∂P) -
      (∫ x,effectivePathLeftRead t x ∂P)*(∫ x,effectivePathRightRead s x ∂P) := by
  dsimp only
  have hRead : (fun y : ℝ=>pathBoolWeight (decide (u<y)))=effectiveProbeEventWeight (Ioi u) := by
    funext y
    exact effective_bool_eq_event_weight _ _ _ (by
      simp only [decide_eq_true_eq, Set.mem_Ioi])
  have h := effective_event_weight_mean ρ (measurableSet_Ioi (a:=u))
  rw [←hRead] at h
  unfold offLifetimeTail at hρ
  rw [hρ] at h
  rw [effectivePassiveConeMoment,h,one_mul,effective_finite_path_covariance_expansion]

/-- The actual native packed summand is exactly the active covariance, not a
conditional law in which the true process gains a closing edge. -/
theorem adjacent_open_canonical_cell_is_active
    (n : ℕ) (T : Offer) {L : ℕ} (v : ℕ) (xs : Fin (L+1)↪ℕ)
    (roots : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ) (h : PrefixTrace (lowerCommonSteps n))
    (hg : traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h)
    (hf : conePathClosure xs∉(host (physicalCompleteGraph n) h).toFinset)
    (hT : Eligible (conePathClosure xs::host (physicalCompleteGraph n) h) T)
    (hValid : (OpenWedgeChartCore.mk L xs).valid T
      (conePathClosure xs::host (physicalCompleteGraph n) h) v (roots 0).val (conePathClosure xs))
    (hL : 4*L≤nativeTerminalDepth n) (ht : t 2<2) :
    let G := host (physicalCompleteGraph n) h
    let os := seedDisabledCatalog (physicalCompleteOffers n) G T
    let ban := nativeLongConeBan os (conePathCore v xs)
    let q := nativeTerminalDepth n
    ∀ y,canonicalNativeOpenWedgeOrdinaryCfg n T L v xs t h=some y → y.t=t →
      let ν := fun i=>nativeEffectivePortLifeLaw (os:=os) (B:=2*q) ban (q/2-1)
        (nativePathPort (OpenWedgeNativeConeCfg.spoke y) (OpenWedgeNativeConeCfg.rim y) i)
      let P := (Measure.pi (fun _ : Fin L=>clockMeasure)).prod (Measure.pi ν)
      nativeOpenWedgeCanonicalEffectiveCell n T v xs roots t h =
        (∫ x,effectivePathLeftRead (t 0) x*effectivePathRightRead (t 1) x ∂P) -
        (∫ x,effectivePathLeftRead (t 0) x ∂P)*(∫ x,effectivePathRightRead (t 1) x ∂P) := by
  intro G os ban q y hy hyT ν P
  have hSeed : conePathClosure xs∈faceEdges T := by
    rw [hValid.2.2.2.1]
    exact mem_insert_self _ _
  have hFake := open_wedge_virtual_closed_port_tail_one (physicalCompleteOffers n) T
    (conePathClosure xs) hf hSeed ban (2*q) (q/2-1) y.e₂ y.h2 ht
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  letI (i : EffectivePathLifeKey L) : IsProbabilityMeasure (ν i) := by
    unfold ν nativeEffectivePortLifeLaw PriorityClockLaw.clockMeasure
    exact isProbabilityMeasure_map (measurable_effective_port_life_on_block ban _ (q/2-1)).aemeasurable
  have hG : traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h ∧
      conePathClosure xs∉G.toFinset ∧ Eligible (conePathClosure xs::G) T ∧
      (OpenWedgeChartCore.mk L xs).valid T (conePathClosure xs::G) v (roots 0).val (conePathClosure xs) :=
    ⟨hg,hf,hT,hValid⟩
  unfold nativeOpenWedgeCanonicalEffectiveCell
  dsimp only
  rw [if_pos hG,hy]
  unfold OpenWedgeNativeConeCfg.effectiveScore
  dsimp only
  rw [if_neg (Nat.not_lt.mpr hL),hyT]
  exact adjacent_passive_cone_eq_active_covariance (fun _=>clockMeasure) ν _ (t 0) (t 1) (t 2) hFake

#print axioms adjacent_open_canonical_cell_is_active
end
end JSP960.TrueFourCycle
