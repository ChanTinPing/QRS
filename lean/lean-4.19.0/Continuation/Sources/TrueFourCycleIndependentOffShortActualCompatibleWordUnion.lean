module

public import TrueFourCycleIndependentOffShortActualCompatibleWordWeight
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- At each (ordered) port, all admissible words have one length and
one actual marked type. The fixed-root signed price is unchanged. -/
theorem off_short_actual_compatible_word_union
    (N d B J a b : ℕ) (G : Graph) (e : CutEdge G) (h : ℝ) :
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
    let P := (degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G).attach.filter
      (fun p=>p.val∈offShortCleanLocalPorts N d a b G)
    let W (k : ℕ) (p : degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G) :=
      (offShortTrueBackToRoot hw e k (offShortActualLocalStart N d a b G p)).filter
        (fun W=>B≤W.length ∧ W.length+1+a+b≤J ∧
          ∀ i,¬offFreshActualBadLabelAt (offShortActualLocalStart N d a b G p) W i)
    (∑ τ∈T,∑ k∈range (J+1),∑ p∈P.filter (fun p=>p.val.2.2=τ),
      ∑ u∈W k p,offShortActualPortLeadingWeight h a b u) =
    ∑ p∈P,∑ u∈(offShortActualPortWordsAtRoot N d a b J G e p).filter
      (fun W=>B≤W.length ∧ W.length+1+a+b≤J ∧
        ∀ i,¬offFreshActualBadLabelAt (offShortActualLocalStart N d a b G p) W i),
      offShortActualPortLeadingWeight h a b u := by
  intro T hw P W
  let v (u : List (OffFreshBackwardMove G T)) := offShortActualPortLeadingWeight h a b u
  have hType (p : degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G) : p.val.2.2∈T := by
    obtain ⟨e,_,hP⟩ := mem_biUnion.mp p.property
    obtain ⟨⟨m,n⟩,hPair,hr⟩ := mem_image.mp hP
    have hm := (Finset.mem_product.mp (Finset.mem_filter.mp hPair).1).1
    have hT := (degree_gate_direct_roster_spec T d e none m.1 m.2).mp hm |>.2.2.1
    exact (congrArg (fun z : DegreeGateHostMarkedObject=>z.2.2) hr) ▸ hT
  have hW (p : degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G) :
      (range (J+1)).biUnion (fun k=>W k p) =
      (offShortActualPortWordsAtRoot N d a b J G e p).filter
        (fun W=>B≤W.length ∧ W.length+1+a+b≤J ∧
          ∀ i,¬offFreshActualBadLabelAt (offShortActualLocalStart N d a b G p) W i) := by
    ext u
    simp only [W,offShortActualPortWordsAtRoot,Finset.mem_biUnion,Finset.mem_filter]
    constructor
    · rintro ⟨k,hk,hu,hRest⟩
      exact ⟨⟨k,hk,hu⟩,hRest⟩
    · rintro ⟨⟨k,hk,hu⟩,hRest⟩
      exact ⟨k,hk,hu,hRest⟩
  have hSum (p : degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G) :
      (∑ k∈range (J+1),∑ u∈W k p,v u)=∑ u∈(range (J+1)).biUnion (fun k=>W k p),v u := by
    symm
    apply Finset.sum_biUnion
    intro k _ l _ hne
    apply Finset.disjoint_left.mpr
    intro u hk hl
    exact hne ((off_short_true_back_to_root_legal hw e k _ u (Finset.mem_filter.mp hk).1).1.symm.trans
      (off_short_true_back_to_root_legal hw e l _ u (Finset.mem_filter.mp hl).1).1)
  change (∑ τ∈T,∑ k∈range (J+1),∑ p∈P.filter (fun p=>p.val.2.2=τ),∑ u∈W k p,v u)=_
  conv_lhs => simp only [Finset.sum_filter]
  calc
    _ = ∑ p∈P,∑ k∈range (J+1),∑ τ∈T,if p.val.2.2=τ then ∑ u∈W k p,v u else 0 := by
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _=>Finset.sum_comm)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      rw [←hW p,←hSum p]
      -- Simplify the unique marked type before summing lengths.
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_eq_single_of_mem p.val.2.2 (hType p)]
      · simp
      · exact fun t _ ht=>ite_eq_right (Ne.symm ht)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
