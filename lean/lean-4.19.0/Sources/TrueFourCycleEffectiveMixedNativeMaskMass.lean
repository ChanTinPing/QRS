module

public import TrueFourCycleEffectiveMixedPositiveOccupiedSpoke
public import TrueFourCycleEffectiveSignedPrefixSpokeCertificate
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset Filter
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Classical BigOperators Topology
noncomputable section

theorem effective_native_occupied_mask_mass {N r i : ℕ} {a : ℝ}
    (hN : 12≤N) (ha : 0<a) (g : Graph) (hg : degreeGateStrongPrefix N r a i g)
    (u : GraphVertex g) :
    let h := sharedBFLD N i
    ∑ x,∑ y,(h*effectivePhysicalLink g u h x y)≤(Fintype.card (effectivePhysicalSpoke g u):ℝ)*(2*h) := by
  intro h
  let T := liveProposals (physicalCompleteOffers N) g
  have hw : ∀ t∈T,Eligible g t := fun _ ht=>(mem_filter.mp ht).2
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hi : i≤lowerCommonSteps N := hg.1.1.1.1
  have hh : 0<h := zero_lt_one.trans_le (native_moving_stripe_pointwise N hN i hi).1
  have hEq : h=wheelCutDensity N (lowerCommonM₀ N) i := by
    unfold h
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  obtain ⟨_,_,hGeo⟩ := complete_accepted_geometry hg.1.1.1.2.1
  have hSort (f : Edge) (hf : f∈g.toFinset) : f.1<f.2 := (hGeo f (List.mem_toFinset.mp hf)).1
  have hBounds (f : Edge) (hf : f∈g.toFinset) : f.2<N := (hGeo f (List.mem_toFinset.mp hf)).2
  have hPool := degree_gate_complete_pool_of_geometry N g
    (fun f hf=>hBounds f (List.mem_toFinset.mpr hf))
  let Δ := ⌊2*h⌋₊
  have hΔ : ∀ f∈g.toFinset,(edgeHitChoices T f).card≤Δ := by
    intro f hf
    apply (Nat.le_floor_iff (by positivity)).mpr
    have hRow := (abs_le.mp (hg.1.1.1.2.2 f hf)).2
    rw [←hEq] at hRow
    have hη1 : (N:ℝ)^(-a)≤1 := by
      rw [←Real.rpow_zero (N:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    linarith only [hRow,mul_le_mul_of_nonneg_right hη1 hh.le]
  have hR := (effective_physical_link_rows g T hw hPool hSort hBounds hΔ h hh.le u).1
  have hb (x) : ∑ y,h*effectivePhysicalLink g u h x y≤(2*h) := by
    rw [←Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (hR x) hh.le).trans ?_
    rw [←mul_assoc,mul_comm h (Δ:ℝ),mul_assoc,mul_inv_cancel₀ hh.ne',mul_one]
    exact Nat.floor_le (by positivity)
  simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun x _=>hb x))

#print axioms effective_native_occupied_mask_mass
end
end JSP960.TrueFourCycle

