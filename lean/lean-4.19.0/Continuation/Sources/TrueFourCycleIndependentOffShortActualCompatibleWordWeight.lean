module

public import TrueFourCycleIndependentOffShortActualRelaxedAllPortsKernel
public import TrueFourCycleIndependentOffShortActualRelativeColumn
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Closed compatible cells have identical word price under the actual
dependent equivalence, including its sign. -/
theorem off_short_actual_compatible_cell_word_weight
    (N d k B L J a b : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (hComplete : G.toFinset⊆(physicalCompleteGraph N).toFinset)
    (hB : B≤k) (hJ : k+1+a+b≤J) (hD : J<d) (ha : a≤L) (hb : b≤L) (h : ℝ) :
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
    let P := (degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G).attach.filter
      (fun p=>p.val∈offShortCleanLocalPorts N d a b G ∧ p.val.2.2=τ)
    (∑ z∈offShortActualOrderedLengthCell N d k B L J a b G base τ e hSort,
      offShortActualNativeLeadingWeight h k z) =
      ∑ p∈P,∑ W∈(offShortTrueBackToRoot hw e k (offShortActualLocalStart N d a b G p)).filter
        (fun W=>B≤W.length ∧ W.length+1+a+b≤J ∧
          ∀ i,¬offFreshActualBadLabelAt (offShortActualLocalStart N d a b G p) W i),
          offShortActualPortLeadingWeight h a b W := by
  intro T hw P
  let A := offShortActualOrderedLengthCell N d k B L J a b G base τ e hSort
  let W (p : degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G) :=
    (offShortTrueBackToRoot hw e k (offShortActualLocalStart N d a b G p)).filter
        (fun W=>B≤W.length ∧ W.length+1+a+b≤J ∧
          ∀ i,¬offFreshActualBadLabelAt (offShortActualLocalStart N d a b G p) W i)
  let E := offShortActualNativeToCleanWordBank N d k B L J a b G base τ e hSort
    hComplete hB hJ hD ha hb
  let F := P.sigma W
  let D : A ≃ F := E.trans {
    toFun := fun x=>⟨⟨x.1.val,x.2.val⟩,Finset.mem_sigma.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,x.1.property⟩,x.2.property⟩⟩
    invFun := fun y=>⟨⟨y.val.1,(Finset.mem_filter.mp (Finset.mem_sigma.mp y.property).1).2⟩,
      ⟨y.val.2,(Finset.mem_sigma.mp y.property).2⟩⟩
    left_inv := fun ⟨p,w⟩=>rfl
    right_inv := fun ⟨⟨p,w⟩,hw⟩=>rfl }
  let weight := (-1:ℝ)^(k+1+a+b)*degreeGateModelQ h 1*degreeGateForkMass h a b (k+1) 1
  have hL (z : A) : offShortActualNativeLeadingWeight h k z.val=weight := by
    obtain ⟨_,hW,hV⟩ := Finset.mem_filter.mp z.property
    have ha' : k+1+a-(k+1)=a := by omega
    have hb' : k+1+b-(k+1)=b := by omega
    simp only [offShortActualNativeLeadingWeight,hW,hV,ha',hb',weight]
  have hR (y : F) : offShortActualPortLeadingWeight h a b y.val.2=weight := by
    have hY := (Finset.mem_filter.mp (Finset.mem_sigma.mp y.property).2).1
    have hK := (off_short_true_back_to_root_legal hw e k
      (offShortActualLocalStart N d a b G y.val.1) y.val.2 hY).1
    simp only [offShortActualPortLeadingWeight,hK,weight]
  rw [Finset.sum_sigma' (σ:=fun _=>List (OffFreshBackwardMove G T)) P W (fun _ w=>offShortActualPortLeadingWeight h a b w)]
  change (∑ z∈A,offShortActualNativeLeadingWeight h k z)=
    ∑ y∈F,offShortActualPortLeadingWeight h a b y.2
  have hSum := D.sum_comp (fun y : F=>offShortActualPortLeadingWeight h a b y.val.2)
  simp only [Finset.univ_eq_attach] at hSum
  calc
    _ = ∑ z∈A.attach,offShortActualPortLeadingWeight h a b (D z).val.2 := by
      rw [←Finset.sum_attach]
      exact Finset.sum_congr rfl fun z _=>(hL z).trans (hR (D z)).symm
    _ = _ := hSum.trans (Finset.sum_attach F (fun y=>offShortActualPortLeadingWeight h a b y.2))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
