module

public import TrueFourCycleIndependentOffShortActualOrientationFactor
public import TrueFourCycleIndependentOffShortTableRawCard
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- Every distinct admitted native pair with the actual common cut
appears once in the literal short list, up to exchanging the marks. -/
theorem off_short_physical_list_orientation_complete
    (N d k J : ℕ) (G : Graph) (e : Edge) (τ : Offer) (W V : DegreeGateWord)
    (hA : offShortOriginalAdmitted (liveProposals (physicalCompleteOffers N) G) e d k τ W V)
    (hNe : W≠V) (hJ : W.length+V.length≤J+(k+1)) :
    (e,(W,V),τ)∈degreeGatePhysicalShortMarkObjects N d J G e τ ∨
      (e,(V,W),τ)∈degreeGatePhysicalShortMarkObjects N d J G e τ := by
  let T := liveProposals (physicalCompleteOffers N) G
  have hm := (degree_gate_direct_roster_spec T d e none W τ).mpr hA.1
  have hn := (degree_gate_direct_roster_spec T d e none V τ).mpr hA.2.1
  let m : ↥(degreeGateDirectRoster T d e none) := ⟨(W,τ),hm⟩
  let n : ↥(degreeGateDirectRoster T d e none) := ⟨(V,τ),hn⟩
  let L := (degreeGatePhysicalTauRoster N d G e τ).toList
  have hmL : m∈L := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)
  have hnL : n∈L := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)
  have hMN : m≠n := fun h=>hNe (congrArg (fun x=>x.val.1) h)
  have hShared := (hA.2.2 k).mpr (by omega)
  obtain ⟨hW,hV,_⟩ := hShared
  have hc := degree_gate_actual_fork_exact_card T d e none (W,τ) (V,τ) hm hn
    (k+1) (by change k+1 ≤ W.length; omega) (by change k+1 ≤ V.length; omega) hA.2.2
  have hf : ∀ i,DegreeGateSharedIndex V W i↔i<k+1 := by
    intro i
    rw [←hA.2.2 i]
    constructor
    · rintro ⟨h₁,h₂,hEq⟩
      exact ⟨h₂,h₁,hEq.symm⟩
    · rintro ⟨h₁,h₂,hEq⟩
      exact ⟨h₂,h₁,hEq.symm⟩
  have hc' := degree_gate_actual_fork_exact_card T d e none (V,τ) (W,τ) hn hm
    (k+1) (by change k+1 ≤ V.length; omega) (by change k+1 ≤ W.length; omega) hf
  rcases off_true_two_marks_orientation_exists L m n hmL hnL hMN with ⟨A,hO⟩|⟨A,hO⟩
  · left
    apply Finset.mem_filter.mpr
    refine ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨(m,n,A),hO,rfl⟩),?_⟩
    unfold degreeGateNativePositiveCount
    rw [hc]
    change W.length+(V.length-(k+1))≤J
    omega
  · right
    apply Finset.mem_filter.mpr
    refine ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨(n,m,A),hO,rfl⟩),?_⟩
    unfold degreeGateNativePositiveCount
    rw [hc']
    change V.length+(W.length-(k+1))≤J
    omega

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
