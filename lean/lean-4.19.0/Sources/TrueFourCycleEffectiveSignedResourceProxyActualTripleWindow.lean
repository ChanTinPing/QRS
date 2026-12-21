module

public import TrueFourCycleEffectiveSignedResourceProxyPhysicalTripleLink
public import TrueFourCycleEffectiveMixedNativeMaskMass
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset Filter Set JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 4200000 in
theorem effective_proxy_accepted_link_local_cap
    {n r i : ℕ} {a : ℝ} {g : Graph} (hn : 12≤n)
    (hLate : JSP960.BookSingleSurvival.IntegerCut.actualCut (1/7) n ≤ i)
    (hg : degreeGateStrongPrefix n r a i g) (u : GraphVertex g) :
    let D := sharedBFLD n i
    let ζ := nativeDegreeMovingStripe n i
    let A := effectivePhysicalLink g u D
    (∀ x y,0≤A x y) ∧ (∀ x, (∑ y,A x y) ≤ 1+ζ) ∧
      ∀ x y,x≠y→(A*A) x y≤(r:ℝ)/D^2 := by
  intro D ζ A
  have hi : i≤lowerCommonSteps n := hg.1.1.1.1
  have hd : 0<D := zero_lt_one.trans_le (native_moving_stripe_pointwise n hn i hi).1
  have hNo : ¬degreeGateTripleLarge n r g := fun h=>hg.2 (Or.inr ⟨hLate,h⟩)
  have hGeom := (complete_accepted_geometry hg.1.1.1.2.1).2.2
  have hSort (e : Edge) (he : e∈g.toFinset) : e.1<e.2 := (hGeom e (List.mem_toFinset.mp he)).1
  have hV (e : Edge) (he : e∈g.toFinset) : e.2<n := (hGeom e (List.mem_toFinset.mp he)).2
  let T := liveProposals (physicalCompleteOffers n) g
  let hw : ∀ t∈T,Eligible g t := fun _ hq=>(mem_filter.mp hq).2
  have hPool := degree_gate_complete_pool_of_geometry n g (fun e he=>hV e (List.mem_toFinset.mpr he))
  have hEq : D=wheelCutDensity n (lowerCommonM₀ n) i := by
    unfold D
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  have hz : 0≤ζ := (one_div_nonneg.mpr (Real.sqrt_nonneg _)).trans (native_moving_stripe_pointwise n hn i hi).2.2.2.1
  let Δ := ⌊(1+ζ)*D⌋₊
  have hΔ (e : Edge) (he : e∈g.toFinset) : (edgeHitChoices T e).card≤Δ := by
    apply (Nat.le_floor_iff (by positivity)).mpr
    have hR := degree_gate_true_moving_live_rows n r i a g hg ⟨e,he⟩
    rw [←hEq] at hR
    change |((edgeHitChoices T e).card:ℝ)-D|≤ζ*D at hR
    nlinarith only [(abs_le.mp hR).2]
  refine ⟨fun x y=>?_,fun x=>?_,fun x y hxy=>effective_proxy_actual_link_square_offdiag n r g u hSort hV hNo x y hxy⟩
  · change 0≤effectivePhysicalLink g u D x y
    unfold effectivePhysicalLink
    split_ifs <;> positivity
  · have H := (effective_physical_link_rows g T hw hPool hSort hV hΔ D hd.le u).1 x
    have hDf : (Δ:ℝ)≤(1+ζ)*D := Nat.floor_le (by positivity)
    exact H.trans ((mul_le_mul_of_nonneg_right hDf (by positivity : 0≤D⁻¹)).trans_eq (by field_simp [hd.ne']))

#print axioms effective_proxy_accepted_link_local_cap
end
end JSP960.TrueFourCycle
