module

public import TrueFourCycleIndependentOffShortActualOrderedWidthMoments
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- First actual stopped moment with the identical fixed port width
used by the other three costs. Calibration remains on the original
ordered cells and all root columns are paid only once. -/
theorem off_short_release_actual_relative_moment
    (N i d B L J : ℕ) (base : Offer) (dial h ζ η : ℝ)
    (hEq : h=wheelCutDensity N (lowerCommonM₀ N) i) (hD : J<d)
    (good : ℕ→Graph→Prop)
    (hGeom : ∀ G,good i G→G.toFinset⊆(physicalCompleteGraph N).toFinset ∧
      ∀ f : CutEdge G,f.val.1≤f.val.2)
    (hh : 1≤h) (hζ : 0≤ζ) (hSmall : ζ*degreeGateNormHorizon h≤1)
    (hClock : 2*degreeGateNormHorizon h=Real.log (1+2*h))
    (hη : 0≤η) (hq : 0≤degreeGateModelQ h 1)
    (hRow : ∀ G,good i G→let T := liveProposals (physicalCompleteOffers N) G
      let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
      ∀ e : CutEdge G, h⁻¹*(∑ τ : CutFace T,∑ j : CutEdge G,
        if e∈physicalFace G T hw τ ∧ j∈physicalFace G T hw τ ∧ j≠e
        then (1:ℝ) else 0) ≤ 2*(1+ζ))
    (hWidth : ∀ a≤L,∀ b≤L,
      guardedHostMean (physicalCompleteOffers N) good
        (fun G=>h⁻¹^(a+1+b)*((degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G).card:ℝ))
        i 0 (physicalCompleteGraph N)≤offShortReleaseLocalWidth a b*((N:ℝ)*h))
    (hCal : ∀ G,(hg : good i G)→∀ e : CutEdge G,∀ τ∈liveProposals (physicalCompleteOffers N) G,
      ∀ k∈range (J+1),∀ a∈range (L+1),∀ b∈range (L+1),
      let A := offShortActualOrderedLengthCell N d k B L J a b G base τ e (hGeom G hg).2
      |(∑ z∈A,degreeGateNativeMarkedCoefficient N d G 1 dial z)-
        (∑ z∈A,offShortActualNativeLeadingWeight h k z)|≤
        (A.card:ℝ)*(η*(degreeGateModelQ h 1*degreeGateForkMass h a b (k+1) 1))) :
    guardedHostMean (physicalCompleteOffers N) good
      (offShortActualHostDebt N i d B L J base dial 0) i 0 (physicalCompleteGraph N) ≤
      (degreeGateModelQ h 1*offShortReleasePortWidth N L h)*((3*Real.exp 2)*h*η) := by
  let q := degreeGateModelQ h 1
  let S := degreeGateNormHorizon h
  let F (a b : ℕ) (G : Graph) :=
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
    ∑ p∈(degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G).attach,
      q*η*(∑ k∈range (J+1),(h^k*degreeGateForkMass h a b (k+1) 1)*
        (∑ e : CutEdge G,((offShortTrueIncidenceMatrix G T hw h)^k) e (offShortActualLocalPivot N d a b G p)))
  refine (off_fresh_short_guarded_host_mono_at_terminal (physicalCompleteOffers N) good _
    (fun G=>∑ a∈range (L+1),∑ b∈range (L+1),F a b G)
    0 i (physicalCompleteGraph N) (fun G hg=>?_)).trans ?_
  · have hg' : good i G := by simpa using hg
    obtain ⟨hComplete,hSort⟩ := hGeom G hg'
    simp only [offShortActualHostDebt,←hEq,dite_eq_left hSort,ite_true]
    have ht := off_short_actual_relative_all_roots N d B L J G base hSort hComplete hD
      dial h η (by linarith) hη hq (hCal G hg')
    refine ht.trans_eq ?_
    unfold F
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.univ_eq_attach]
  · rw [offShortGuardedFiniteSum,off_short_release_port_width_ordered]
    simp only [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro a ha
    rw [offShortGuardedFiniteSum]
    apply Finset.sum_le_sum
    intro b hb
    have ha' : a≤L := by have := Finset.mem_range.mp ha; omega
    have hb' : b≤L := by have := Finset.mem_range.mp hb; omega
    have hPow (G : Graph) (hg : good i G) :
        let T := liveProposals (physicalCompleteOffers N) G
        let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
        ∀ k : ℕ,∀ e j : CutEdge G,0≤((offShortTrueIncidenceMatrix G T hw h)^k) e j := by
      intro T hw k
      induction k with
      | zero => intro e j; rw [pow_zero,Matrix.one_apply]; split <;> norm_num
      | succ k ih =>
        intro e j
        rw [pow_succ,Matrix.mul_apply]
        apply Finset.sum_nonneg
        intro f _
        exact mul_nonneg (ih _ _) (by unfold offShortTrueIncidenceMatrix; positivity)
    have hPaid := off_short_actual_stopped_calibrated_ports N i d (J+1) a b good
      h q η (offShortReleaseLocalWidth a b*((N:ℝ)*h)) ζ hq hη
      (fun G=>degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G) (offShortActualLocalPivot N d a b)
      (fun _ _=>Finset.Subset.rfl) hh hζ hSmall hClock hRow hPow
      (by simpa only [Nat.add_comm 1 a] using hWidth a ha' b hb')
    exact hPaid.trans_eq (by unfold q; ring)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
