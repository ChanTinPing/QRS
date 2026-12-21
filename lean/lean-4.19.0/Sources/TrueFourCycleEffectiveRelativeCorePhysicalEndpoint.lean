module

public import TrueFourCycleEffectiveRelativeCorePhysicalFlow
public import TrueFourCycleEffectiveRelativeCoreEndpoint
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Finset Filter Set JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 2500000 in
theorem effective_core_physical_relative_terminal {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) :
    ∀ᶠ N : ℕ in atTop, ∀ r i : ℕ, ∀ g, degreeGateStrongPrefix N r a i g →
      let h := sharedBFLD N i
      let R := degreeGateNormHorizon h
      let X := (N:ℝ)^v
      let T := liveProposals (physicalCompleteOffers N) g
      let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
      let C := physicalCatalog g T hw
      ∀ (F : Finset Edge) (V : Finset ℕ) (B : Finset Offer),
        ((F.card+V.card+B.card:ℕ):ℝ)≤X →
        let D := effectiveDirectedCoreCatalogue C (fun e=>e.val∉F ∧ e.val.1∉V ∧ e.val.2∉V)
          (fun q=>q.val∉B)
        ∃ K K' : C(ClockWindow,(CutEdge g×CutFace T)→ℝ),
          Tendsto C.depthMap atTop (𝓝 K) ∧ Tendsto D.depthMap atTop (𝓝 K') ∧
          ∀ e,
            let m := C.survive (extendMap K) e 1
            let m' := D.survive (extendMap K') e 1
            |m'-m|≤(61480*X^3/h)*|m| ∧
            ∀ q,
              let p := C.omit (extendMap K) e q 1
              let p' := D.omit (extendMap K') e q 1
              |p'-p|≤(61480*X^3/h+768*R/h)*|p| := by
  filter_upwards [effective_core_physical_relative_flow ha haε hv hvε,
    effective_core_physical_inputs ha haε hv hvε,effective_core_physical_numbers hv hvε,
    eventually_ge_atTop (12:ℕ)] with N hFlow hInput hNum hN
  intro r i g hg h R X T hw C F V B hLen D
  have hi : i≤lowerCommonSteps N := hg.1.1.1.1
  obtain ⟨hh,_,_,_,_,_,_,hCap⟩ := hNum i hi
  obtain ⟨K,K',hK,hK',hWin⟩ := hFlow r i g hg F V B hLen
  obtain ⟨_,_,L,hL,hOld⟩ := hInput r i g hg
  have hKL : L=K := tendsto_nhds_unique hL hK
  subst L
  obtain ⟨q₀,hq₀⟩ := degree_gate_t4_good_nonempty N hN a ha i g hg.1
  let q : CutFace T := ⟨q₀,hq₀⟩
  let J := extendMap K
  let J' := extendMap K'
  refine ⟨K,K',hK,hK',fun e=>⟨?_,?_⟩⟩
  · apply effective_core_relative_continuous_endpoint _ _
      (effective_core_survive_continuous D J' (continuous_extendMap K') e)
      (effective_core_survive_continuous C J (continuous_extendMap K) e) hh
    intro s hs
    exact ⟨((hOld s hs e).2 hCap q).2.1.ne',(hWin s hs e).1⟩
  · intro b
    apply effective_core_relative_continuous_endpoint _ _
      (continuous_omit D J' (continuous_extendMap K') e b)
      (continuous_omit C J (continuous_extendMap K) e b) hh
    intro s hs
    refine ⟨((hOld s hs e).2 hCap b).2.2.1.ne',?_⟩
    let t := degreeGateTime h s
    let z := effectiveCoreRootRatio C D J J' e t
    let u := effectiveCoreOmittedRatio C D J J' e b t
    change |u|≤_
    calc
      _ = |(u-z)+z| := by rw [sub_add_cancel]
      _ ≤ |u-z|+|z| := abs_add_le _ _
      _ ≤ _ := by
        have H₁ := (hWin s hs e).1
        have H₂ := (hWin s hs e).2 b
        exact (add_le_add H₂ H₁).trans_eq (add_comm _ _)

#print axioms effective_core_physical_relative_terminal
end
end JSP960.TrueFourCycle
