module

public import TrueFourCycleLongInjectiveRelativeLinkWindow
public import TrueFourCycleLongInjectivePhysicalSpokeDegree
public import TrueFourCycleEffectivePhysicalAnchorFixedWord
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def longInjectiveDegreeRelative (N i : ℕ) : ℝ :=
  (longInjectiveDegreeThreshold N i+1)/(N:ℝ)

theorem longInjective_actual_spoke_nominal_degree (N : ℕ) (hn : 12≤N)
    (z : TrackingState) (hi : z.index≤sharedBFLH N) (hz : physicalCompleteStateOK N z)
    (hS : longInjectiveStripe N z) (hGood : ¬longInjectiveDegreeBad N z) (u : GraphVertex z.graph) :
    let d := (N:ℝ)*sharedBFLp N z.index
    |(Fintype.card (effectivePhysicalSpoke z.graph u):ℝ)-d|≤
      longInjectiveDegreeRelative N z.index*d := by
  intro d
  let p := sharedBFLp N z.index
  let j := z.index
  let c := (Fintype.card (effectivePhysicalSpoke z.graph u):ℝ)
  have hn₀ : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp : 0<p := longInjective_density_pos hn hi
  have h := (longInjective_spoke_sharp_accepted_degree N hn z hi hz hS hGood u).le
  have hN : ((N-1:ℕ):ℝ)=(N:ℝ)-1 := by rw [Nat.cast_sub (show 1≤N by omega), Nat.cast_one]
  change |c/p-((N-1:ℕ):ℝ)|≤longInjectiveDegreeThreshold N j at h
  rw [hN] at h
  have H : |c/p-(N:ℝ)|≤longInjectiveDegreeThreshold N j+1 := by
    have HH := abs_sub_le (c/p) ((N:ℝ)-1) (N:ℝ)
    rw [show (N:ℝ)-1-(N:ℝ)= -1 by ring,abs_neg,abs_one] at HH
    exact HH.trans (add_le_add_right h _)
  change |c-(N:ℝ)*p|≤_
  rw [show c-(N:ℝ)*p=(c/p-(N:ℝ))*p by field_simp [hp.ne']; ring,
    abs_mul,abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_right H hp.le).trans_eq ?_
  unfold longInjectiveDegreeRelative d j p
  field_simp [hn₀.ne']
  ring

def longInjectiveLinkBaseError (N i q : ℕ) : ℝ :=
  (2*(q:ℝ)*3^q+1)*longInjectiveDelta N i

def longInjectiveLinkWindowError (N i q J : ℕ) : ℝ :=
  2*(longInjectiveLinkBaseError N i q+4*(J:ℝ)*longInjectiveDelta N i+longInjectiveDegreeRelative N i)

/-- All finite power prices on the genuine accepted graph. Only the
explicit old-wheel spectral bound is used to resolve q fixed letters;
sharp codegree and sharper degree events determine the accuracy. -/
theorem longInjective_actual_nominal_link_window
    (N : ℕ) (hn : 12≤N) (z : TrackingState) (hi : z.index≤sharedBFLH N)
    (hz : physicalCompleteStateOK N z) (hStripe : longInjectiveStripe N z)
    (hDegree : ¬longInjectiveDegreeBad N z)
    (q J : ℕ) (η : ℝ) (hη : 0≤η)
    (hδ : 0≤longInjectiveDelta N z.index) (hδ₁ : longInjectiveDelta N z.index≤1)
    (hD₀ : 0≤longInjectiveDegreeRelative N z.index) (hD₁ : longInjectiveDegreeRelative N z.index≤1/2)
    (hBase : longInjectiveLinkBaseError N z.index q≤1)
    (hTotal : longInjectiveLinkWindowError N z.index q J≤1)
    (hSmall : (J:ℝ)*longInjectiveDelta N z.index≤1/2)
    (hEnough : η^(q+1)≤longInjectiveDelta N z.index/(N:ℝ))
    (hSpec : ∀ u : GraphVertex z.graph,let T := liveProposals (physicalCompleteOffers N) z.graph
      ‖localLinkDiscrepancy (physicalTransition z.graph T (fun _ hq=>(mem_filter.mp hq).2)
        (sharedBFLD N z.index)) (graphLeft z.graph) (graphRight z.graph) u‖≤η) :
    let h := sharedBFLD N z.index
    let d := (N:ℝ)*sharedBFLp N z.index
    ∀ u : GraphVertex z.graph,
      let K := effectivePhysicalLink z.graph u h
      (∀ r>0,r≤J→∀ s t,(K^r) s t≤2/h) ∧
      (∀ r≥q+1,r≤J→∀ s t,(K^r) s t≤2/d) ∧
      ∀ r≥q+1,r≤J→∀ s t,|(K^r) s t-1/d|≤longInjectiveLinkWindowError N z.index q J/d := by
  intro h d u K
  have hn₀ : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp := longInjective_density_pos hn hi
  have hh : 0<h := by unfold h sharedBFLD; positivity
  have hd : 0<d := by unfold d; positivity
  have hR := (longInjective_physical_link_sharp_accepted_rows N hn z hi hz hStripe u).1
  have hDe := longInjective_actual_spoke_nominal_degree N hn z hi hz hStripe hDegree u
  have hBase' (s t : effectivePhysicalSpoke z.graph u) :
      |(K^(q+1)) s t-(Fintype.card (effectivePhysicalSpoke z.graph u):ℝ)⁻¹|≤
        longInjectiveLinkBaseError N z.index q*(Fintype.card (effectivePhysicalSpoke z.graph u):ℝ)⁻¹ := by
    let c := (Fintype.card (effectivePhysicalSpoke z.graph u):ℝ)
    have hc : 0<c := by
      letI : Nonempty (effectivePhysicalSpoke z.graph u) := ⟨s⟩
      unfold c
      exact_mod_cast Fintype.card_pos
    have H := longInjective_actual_live_row hn z hi hz hStripe
    have hcN : c≤N := by
      unfold c
      exact_mod_cast effective_physical_spoke_card_le N z.graph u
        (fun e he=>(H.2.2.2.1 e (List.mem_toFinset.mp he)).1)
        (fun e he=>(H.2.2.2.1 e (List.mem_toFinset.mp he)).2)
    have hE := hEnough.trans (div_le_div_of_nonneg_left hδ hc hcN)
    have hF := longInjective_actual_fixed_relative_block N hn z hi hz hStripe hδ hδ₁ u η hη (hSpec u) q s t
    refine hF.trans ?_
    change 2*longInjectiveDelta N z.index*c⁻¹*(q:ℝ)*3^q+η^(q+1)≤_
    refine (add_le_add_left hE _).trans_eq ?_
    unfold longInjectiveLinkBaseError
    rw [div_eq_mul_inv]
    ring
  have hK₀ (s t : effectivePhysicalSpoke z.graph u) : K s t≤1/h := by
    unfold K effectivePhysicalLink
    split
    · rw [one_div]
    · positivity
  exact longInjective_nominal_link_window K h d (longInjectiveDelta N z.index)
    (longInjectiveLinkBaseError N z.index q) (longInjectiveDegreeRelative N z.index)
    hh hd hδ hδ₁ (mul_nonneg (show 0≤2*(q:ℝ)*3^q+1 by positivity) hδ) hBase hD₀ hD₁
    (q+1) J hSmall (effective_physical_link_nonneg z.graph u hh.le) hK₀ hR hDe hBase' hTotal

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
