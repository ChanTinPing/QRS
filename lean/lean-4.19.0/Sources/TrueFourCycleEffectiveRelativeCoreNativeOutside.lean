module

public import TrueFourCycleEffectiveRelativeCorePhysicalFlow
public import TrueFourCycleEffectiveRelativeCorePhysicalEndpoint
public import TrueFourCycleEffectiveRelativeCoreOutsideApprox
public import BookSingleSurvivalGlobalRankLaw
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Finset Filter Set MeasureTheory JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Replay JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.GlobalRankLaw
open JSP960.BookSingleSurvival.FirstMoment
open scoped Classical Topology BigOperators ENNReal
noncomputable section

set_option maxHeartbeats 3200000 in
theorem effective_core_native_outside_relative {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) :
    ∀ᶠ N : ℕ in atTop, ∀ r i : ℕ, ∀ g, degreeGateStrongPrefix N r a i g →
      let h := sharedBFLD N i
      let R := degreeGateNormHorizon h
      let X := (N:ℝ)^v
      let A := physicalCompleteOffers N
      let os := suffixCatalog A g
      let hw : ∀ q∈os.toFinset,Eligible g q :=
        fun q hq=>suffixCatalog_eligible A g q hq
      let C := physicalCatalog g os.toFinset hw
      ∀ B : Finset Offer, (B.card:ℝ)≤X →
      ∃ K : C(ClockWindow,(CutEdge g×CutFace os.toFinset)→ℝ),
        Tendsto C.depthMap atTop (𝓝 K) ∧
        ∀ (L d : ℕ), (d=0 ∨ d-1≤L) → 8*h≤(d:ℝ)+2 →
        ∀ (e : HostEdge g) (s : ℝ), s∈Set.Icc 0 R →
          let t := degreeGateTime h s
          let m := C.survive (extendMap K) e t
          let c := outsideSingleCall (os:=os) B L e
          |((Measure.pi (fun _ : Address Unit g (trimOffers os B) L=>clockMeasure))
            {ω | ((callScan c d t).run ω).2=true}).toReal-m|≤
            (61480*X^3/h)*|m|+(2*h)*(2*((4*h)^d/(Nat.factorial (d+1):ℝ))) := by
  filter_upwards [effective_core_physical_relative_flow ha haε hv hvε,
    effective_core_physical_relative_terminal ha haε hv hvε,
    effective_core_physical_inputs ha haε hv hvε,
    effective_core_physical_numbers hv hvε] with N hE hT hI hNum
  intro r i g hg h R X A os hw C B hB
  have hi : i≤lowerCommonSteps N := hg.1.1.1.1
  obtain ⟨hh,_,_,_,_,_,_,hCap⟩ := hNum i hi
  have hSet : os.toFinset=liveProposals A g := by simp [os,suffixCatalog]
  have hParam (Q : Finset Offer) (hq : Q=liveProposals A g) (hQ : ∀ q∈Q,Eligible g q) :
      let F := physicalCatalog g Q hQ
      let D := effectiveDirectedCoreCatalogue F (fun _=>True) (fun q=>q.val∉B)
      (∀ e,((F.offers e).card:ℝ)≤2*h) ∧
      ∃ K K' : C(ClockWindow,(CutEdge g×CutFace Q)→ℝ),
        Tendsto F.depthMap atTop (𝓝 K) ∧ Tendsto D.depthMap atTop (𝓝 K') ∧
        ∀ e s,s∈Set.Icc 0 R →
          let t := degreeGateTime h s
          let g := F.survive (extendMap K) e t
          |D.survive (extendMap K') e t-g|≤(61480*X^3/h)*|g| := by
    subst Q
    intro F D
    have hLen : ((Finset.card (∅:Finset Edge)+Finset.card (∅:Finset ℕ)+B.card:ℕ):ℝ)≤X := by simpa using hB
    obtain ⟨K,K',hK,hK',hWin⟩ := hE r i g hg ∅ ∅ B hLen
    obtain ⟨U,U',hU,hU',hTerm⟩ := hT r i g hg ∅ ∅ B hLen
    obtain ⟨hRow,_,M,hM,hInput⟩ := hI r i g hg
    have hOldF : (fun f : CutEdge g=>f.val∉(∅:Finset Edge) ∧ f.val.1∉(∅:Finset ℕ) ∧
        f.val.2∉(∅:Finset ℕ))=(fun _=>True) := by funext f; simp
    rw [hOldF] at hK' hU' hWin hTerm
    have hEq : U=K := tendsto_nhds_unique hU hK
    have hEq' : U'=K' := tendsto_nhds_unique hU' hK'
    have hEqM : M=K := tendsto_nhds_unique hM hK
    subst U U' M
    refine ⟨hRow,K,K',hK,hK',fun e s hs=>?_⟩
    rcases hs.2.eq_or_lt with hsR|hsR
    · rw [hsR,degree_gate_normal_time_final h hh]
      exact (hTerm e).1
    · have hs' : s∈Set.Ico 0 R := ⟨hs.1,hsR⟩
      let t := degreeGateTime h s
      let J := extendMap K
      let J' := extendMap K'
      have hPos : 0<F.survive J e t := by
        have hHit (q : CutFace (liveProposals A g)) (hq : q∈F.offers e) :
            0<1-J e q t := by
          have H := ((hInput s hs' e).2 hCap q).1
          rw [effectiveRowPresentHit,ite_eq_left hq] at H
          exact sub_pos.mpr (H.trans_lt (by norm_num))
        exact Finset.prod_pos hHit
      have hAlg : D.survive J' e t-F.survive J e t=
        (D.survive J' e t/F.survive J e t-1)*F.survive J e t := by
        rw [sub_mul,one_mul,div_mul_cancel₀ _ hPos.ne']
      change |D.survive J' e t-F.survive J e t|≤_
      rw [hAlg,abs_mul]
      exact mul_le_mul_of_nonneg_right (hWin s hs' e).1 (abs_nonneg _)
  obtain ⟨hRows,K,K',hK,hK',hRelative⟩ := hParam os.toFinset hSet hw
  refine ⟨K,hK,?_⟩
  intro L d hd hDep e s hs t m c
  have ht : t∈Set.Icc (0:ℝ) 1 := by
    rcases hs.2.eq_or_lt with hent|hsmall
    · change degreeGateTime h s∈Set.Icc (0:ℝ) 1
      rw [hent,degree_gate_normal_time_final h hh]
      norm_num
    · rcases hs.1.eq_or_lt with hzero|hpos
      · change degreeGateTime h s∈Set.Icc (0:ℝ) 1
        rw [←hzero,degree_gate_normal_time_zero]
        norm_num
      · exact Set.Ioo_subset_Icc_self (degree_gate_normal_time_interval h s hh ⟨hpos,hsmall⟩)
  have hp := effective_core_outside_tape_factorial_tail B L d e hw hd
    ⟨t,ht⟩ (show 0≤2*h by positivity) (by linarith only [hDep]) K' hK' hRows
  have hm := hRelative e s hs
  let D := effectiveDirectedCoreCatalogue C (fun _=>True) (fun q=>q.val∉B)
  let p := D.survive (extendMap K') e t
  let u := ((Measure.pi (fun _ : Address Unit g (trimOffers os B) L=>clockMeasure))
    {ω | ((callScan c d t).run ω).2=true}).toReal
  change |u-m|≤_
  rw [show u-m=(u-p)+(p-m) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [add_comm]
  exact add_le_add hm (hp.trans_eq (by rw [show 2*(2*h)=4*h by ring]))

#print axioms effective_core_native_outside_relative
end
end JSP960.TrueFourCycle
