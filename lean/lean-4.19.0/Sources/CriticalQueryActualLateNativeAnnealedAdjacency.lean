module

public import CriticalQueryActualLateNativeMixtureKernels
@[expose] public section

/-! Annealed reduction for the actual deletion process. The comparator
has the same density-adaptive size **and actual q** distribution, with
fresh conditioned ER only inside each conditional law. -/
namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Predictable Poissonization JSP960.BookJointSurvival.Timeline
open JSP960.TerminalDegreeAdaptive JSP960.CodegreeMomentAssembly JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Topology
noncomputable section

noncomputable local instance : DecidableEq Offer := Classical.decEq _

def nativeRankSampleLaw (n : ℕ) : OutcomeLaw (OriginalRank n) :=
  actualRankLaw (physicalCompleteOffers n)

def nativeTunedActualMixture (n : ℕ) (t : ℝ) : FiniteLaw (NativeQueryCanvas n) :=
  applyFiniteRandomKernel (nativeFiniteOutcomeLaw (nativeRankSampleLaw n))
    (fun z=>nativeTunedActualKernel n z t)

def nativeTunedReferenceMixture (n : ℕ) (t : ℝ) : FiniteLaw (NativeQueryCanvas n) :=
  applyFiniteRandomKernel (nativeFiniteOutcomeLaw (nativeRankSampleLaw n))
    (fun z=>nativeTunedReferenceKernel n z t)

def nativeTunedEnergyBad (a : ℝ) (n : ℕ) (z : OriginalRank n) : Bool :=
  t4ClassicalBit ((√(n:ℝ))^(3+nativeCriticalEnergyTolerance a/4)<nativeActualTerminalEnergy n z)

def nativeTunedMeanHoleDebt (a t : ℝ) (n : ℕ) : ℝ :=
  pathMean (nativeFiniteOutcomeLaw (nativeRankSampleLaw n)) (fun z=>nativeTunedStoppedHoleDebt n z a t)

theorem native_tuned_energy_gate_extract (a : ℝ) (n : ℕ) (z : OriginalRank n)
    (h : nativeTunedEnergyBad a n z=false) :
    nativeActualTerminalEnergy n z≤(√(n:ℝ))^(3+nativeCriticalEnergyTolerance a/4) := by
  apply le_of_not_gt
  intro he
  have h' : nativeTunedEnergyBad a n z=true := (t4ClassicalBit_iff _).mpr he
  rw [h] at h'
  contradiction

set_option maxHeartbeats 1600000 in
theorem native_tuned_annealed_adjacency_tv_bound (a t : ℝ) (ha : (3/4:ℝ)≤a) (ha' : a<4/5) :
    ∃ E : ℕ→ℝ, Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,
      EventTVBound (nativeTunedActualMixture n t).mass (nativeTunedReferenceMixture n t).mass
        (prob (nativeRankSampleLaw n) (nativeTunedEnergyBad a n)+nativeTunedMeanHoleDebt a t n+E n) := by
  classical
  obtain ⟨η,ξ,E,hEq,_,hξ,hE,hT⟩ := native_critical_adjacency_at_density_tuned_size a t ha ha'
  let H (n : ℕ) := prob (nativeRankSampleLaw n) (nativeFIFOHostBad n (nativeFIFOCap n ξ))
  let E' (n : ℕ) := H n+max (E n) 0
  have hH : Tendsto H atTop (𝓝 0) := native_fifo_joint_host_gate_tendsto ξ hξ
  have hE' : Tendsto E' atTop (𝓝 0) := by
    simpa only [max_self,add_zero] using hH.add (hE.max (show Tendsto (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 0) from tendsto_const_nhds))
  refine ⟨E',hE',?_⟩
  filter_upwards [hT,eventually_ge_atTop (1:ℕ)] with n hT hn
  let P := nativeRankSampleLaw n
  let A := fun z=>nativeTunedActualKernel n z t
  let B := fun z=>nativeTunedReferenceKernel n z t
  let J := nativeFIFOHostBad n (nativeFIFOCap n ξ)
  let V := nativeTunedEnergyBad a n
  let bad := fun z=>J z || V z
  let e := fun z=>nativeTunedStoppedHoleDebt n z a t
  have hLoc (z : OriginalRank n) (hz : bad z=false) :
      EventTVBound (A z).mass (B z).mass (e z+max (E n) 0) := by
    have hz' : J z=false ∧ V z=false := Bool.or_eq_false_iff.mp hz
    let d : Fin n := ⟨0,hn⟩
    have hh := native_tuned_energy_gate_extract a n z hz'.2
    rw [←hEq] at hh
    obtain ⟨hr,hq,h1,hComp⟩ := hT z hz'.1 d hh
    have hr' : nativeDensityTunedSize n z t≤n := by simpa only [Finset.card_univ,Fintype.card_fin] using hr
    let v : NativeTunedValidity n z t := ⟨hn,hr',hq,h1⟩
    have he := native_tuned_stopped_hole_debt_nonneg n z a t
    have hB := hComp (e z) he (by
      change _≤nativeTunedStoppedHoleDebt n z a t
      rw [nativeTunedStoppedHoleDebt,dite_eq_left v]
      exact le_rfl)
    have hFinal := (halfMassL1_mapLaw_contraction _ _ (nativeCanvasLift v.fits)).trans
      ((halfMassL1_le_of_EventTV _ _ _ hB).trans (add_le_add_right (le_max_left (E n) 0) _))
    intro F
    unfold A B
    rw [nativeTunedActualKernel,nativeTunedReferenceKernel,dite_eq_left v,dite_eq_left v]
    exact (eventTV_of_halfMassL1 _ _ F).trans hFinal
  have hMix := native_common_outer_risk P A B bad e (max (E n) 0)
    (fun z=>native_tuned_stopped_hole_debt_nonneg n z a t) (le_max_right _ _) hLoc
  have hBad : prob P bad≤prob P J+prob P V := finite_prob_or_bound P J V
  intro F
  refine (hMix F).trans ?_
  change prob P bad+pathMean (nativeFiniteOutcomeLaw P) e+max (E n) 0≤
    prob P V+pathMean (nativeFiniteOutcomeLaw P) e+(prob P J+max (E n) 0)
  linarith only [hBad]

/-- Precisely two production inputs remain: polynomially sharp degree
energy and small averaged genuine stopped-hole error. -/
theorem native_tuned_annealed_adjacency_given_two_limits (a t : ℝ)
    (ha : (3/4:ℝ)≤a) (ha' : a<4/5)
    (hU : Tendsto (fun n=>prob (nativeRankSampleLaw n) (nativeTunedEnergyBad a n)) atTop (𝓝 0))
    (hHole : Tendsto (nativeTunedMeanHoleDebt a t) atTop (𝓝 0)) :
    Tendsto (fun n=>halfMassL1 (nativeTunedActualMixture n t) (nativeTunedReferenceMixture n t))
      atTop (𝓝 0) := by
  obtain ⟨E,hE,hTV⟩ := native_tuned_annealed_adjacency_tv_bound a t ha ha'
  have hLim := (hU.add hHole).add hE
  simp only [add_zero] at hLim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
  · exact Eventually.of_forall (fun n=>halfMassL1_nonneg _ _)
  · filter_upwards [hTV] with n hn
    exact halfMassL1_le_of_EventTV _ _ _ hn

#print axioms native_tuned_annealed_adjacency_tv_bound
#print axioms native_tuned_annealed_adjacency_given_two_limits
end
end JSP960.CriticalQuery.FixedSample
