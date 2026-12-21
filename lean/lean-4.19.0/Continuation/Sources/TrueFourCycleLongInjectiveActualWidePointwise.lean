module

public import TrueFourCycleLongInjectiveActualOrdinaryRank
public import TrueFourCycleLongInjectiveFiniteDebitLimit
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical ENNReal BigOperators Topology
noncomputable section

/-- Deterministic stopped-host bill for the nominal positive-common
ordinary long summand, including both length tails. No cancellation
between hosts, accepted steps, or rare gradient failures is used. -/
theorem longInjective_actual_wide_pointwise
    (N i d q B L : ℕ) (hn : 12≤N) (G : Graph) (base : Offer) (grad : Edge→ℝ)
    (z : TrackingState) (hzG : z.graph=G) (hzi : z.index=i)
    (hi : z.index≤sharedBFLH N) (hz : physicalCompleteStateOK N z)
    (hStripe : longInjectiveStripe N z) (hδ : longInjectiveDelta N z.index≤1/2)
    (hComp : G.toFinset⊆(physicalCompleteGraph N).toFinset)
    (hDepth : longInjectiveMiddleLogCut N 10≤2*d) (C : ℝ) (hC : 0≤C)
    (hGrad : ∀ e∈G,|grad e|≤C*(N:ℝ)^(1/2-longInjectiveGradGain))
    (hRoot : longInjectiveAcceptedRetainedRootAllDials N i d B L G)
    (Bmid : LongInjectiveMiddleBandAt N i q G grad)
    (b : ℝ) (hb : b∈Icc (0:ℝ) 1)
    (hDeep : ∀ e∈G,∀ τ∈liveProposals (physicalCompleteOffers N) G,
      |longInjectivePhysicalSelectedDeep N d q G e τ
        (longInjectiveActualComplementSelected N d B L (longInjectiveMiddleLogCut N 10) G base) b|≤
          (N:ℝ)^(-6:ℝ)) :
    |offNativeRetainedDialScore N d G (longInjectiveActualSelectedRootRoster N d B L (2*d) G base) grad b|≤
      (12*C)*(N:ℝ)^(-longInjectiveGradGain/2)/Real.sqrt (sharedBFLD N i)+
        (972*Real.exp 1)*(N:ℝ)^(-5:ℝ)+(N:ℝ)^(-3:ℝ) := by
  subst G
  subst i
  let i := z.index
  let h := sharedBFLD N i
  let J := longInjectiveMiddleLogCut N 10
  let Ret := longInjectiveActualSelectedRootRoster N d B L J z.graph base
  let Sel := longInjectiveActualComplementSelected N d B L J z.graph base
  let F := (N:ℝ)^(-1/2+longInjectiveGradGain/2)*Real.sqrt h
  let G₀ := C*(N:ℝ)^(1/2-longInjectiveGradGain)
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp := longInjective_density_pos hn hi
  have hh : 0<h := by unfold h i sharedBFLD; positivity
  have hs (e : CutEdge z.graph) : e.val.1≤e.val.2 :=
    (hz.2.2 e.val (List.mem_toFinset.mp e.property)).1.le
  have hSplit := longInjective_actual_native_score_split N d q B L J z.graph base hs hComp hDepth grad b
  have hR := longInjective_actual_retained_score_from_roots N d z hn hi hz hStripe hδ Ret
    (longInjective_actual_selected_has_root N d B L J z.graph base hComp) grad b G₀ F
    (by unfold G₀; positivity) (by unfold F; positivity) hGrad
    (fun e he=>hRoot base ⟨e,List.mem_toFinset.mpr he⟩ b hb)
  have hRE : 12*G₀*F/h=(12*C)*(N:ℝ)^(-longInjectiveGradGain/2)/Real.sqrt h := by
    unfold G₀ F
    have hE : (N:ℝ)^(1/2-longInjectiveGradGain)*(N:ℝ)^(-1/2+longInjectiveGradGain/2)=
        (N:ℝ)^(-longInjectiveGradGain/2) := by
      rw [←Real.rpow_add hn0]
      congr 1
      ring
    rw [show 12*(C*(N:ℝ)^(1/2-longInjectiveGradGain))*
      ((N:ℝ)^(-1/2+longInjectiveGradGain/2)*Real.sqrt h)=
      (12*C)*((N:ℝ)^(1/2-longInjectiveGradGain)*(N:ℝ)^(-1/2+longInjectiveGradGain/2))*
        Real.sqrt h by ring,hE]
    field_simp [hh.ne',(Real.sqrt_pos.2 hh).ne']
    rw [mul_assoc,←pow_two,Real.sq_sqrt hh.le]
  rw [hRE] at hR
  let dial : ℝ≥0∞ := ENNReal.ofReal b
  letI : Fact (dial≤1) := ⟨by simpa [dial] using ENNReal.ofReal_le_ofReal hb.2⟩
  have hb' : dial.toReal=b := ENNReal.toReal_ofReal hb.1
  have hM := longInjective_actual_middle_step_bound N d q Bmid.D (by omega)
    z.graph h 10 Bmid.δ Bmid.ρ Sel grad dial Bmid.hLower Bmid.hUpper Bmid.hD
    Bmid.hδ₀ Bmid.hδ₁ Bmid.hρ₀ Bmid.hρ₁ Bmid.hLive Bmid.hGrad Bmid.hRows
    (fun τ j hj e Z hz s hs=>Bmid.hRegular dial τ j hj e Z hz s hs)
    (fun τ j hj e u hu s hs=>Bmid.hNamed dial τ j hj e u hu s hs)
  rw [hb',show (5:ℝ)-10= -5 by norm_num] at hM
  have hD := longInjective_actual_deep_score_cap N d q z.graph Sel grad b
    ((N:ℝ)^(-6:ℝ)) (Real.rpow_nonneg hn0.le _) Bmid.hLive Bmid.hGrad hDeep
  have hDE : (N:ℝ)^3*(N:ℝ)^(-6:ℝ)=(N:ℝ)^(-3:ℝ) := by
    rw [←Real.rpow_natCast,←Real.rpow_add hn0]
    norm_num
  rw [hDE] at hD
  rw [hSplit]
  exact ((abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)).trans
    ((add_le_add (add_le_add hR hM) hD).trans_eq (by ring))
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
