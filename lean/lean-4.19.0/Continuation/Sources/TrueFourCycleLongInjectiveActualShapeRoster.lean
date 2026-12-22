module

public import TrueFourCycleLongInjectiveNativeFrameTrunk
public import TrueFourCycleLongInjectiveActualSigma
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def longInjectiveActualAllTypeShape
    (N d k B L J a b : ℕ) (G : Graph) (base : Offer) (e : CutEdge G)
    (hS : ∀ f : CutEdge G,f.val.1≤f.val.2) : Finset DegreeGateHostMarkedObject :=
  (liveProposals (physicalCompleteOffers N) G).biUnion fun τ =>
    longInjectiveOrderedCell N d k B L J a b G base τ e hS

theorem longInjective_actual_shape_type_read
    (N d k B L J a b : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hS : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G))
    (z : DegreeGateHostMarkedObject)
    (hz : z∈longInjectiveOrderedCell N d k B L J a b G base τ e hS) :
    z.2.2=τ := by
  by_cases h : L<a∨L<b
  · rw [longInjectiveOrderedCell,ite_eq_left h] at hz
    exact (off_short_literal_ordered_union_read N d k B J J G base τ e hS he z
      (mem_filter.mp hz).1).2.1
  · simp [longInjectiveOrderedCell,h] at hz

/-- A literal accepted shape has one cap fibre per actual terminal
type. Forgetting the type after graft is injective because it is
still the second mark coordinate of the original object. -/
def longInjective_actual_all_type_sigma_equiv
    (N d k B L J a b : ℕ) (G : Graph) (base : Offer) (e : CutEdge G)
    (hS : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (hComp : G.toFinset⊆(physicalCompleteGraph N).toFinset)
    (hB : B≤k) (hJ : k+1+a+b≤J) (hD : J<d) (hLong : L<a∨L<b) :
    (Σ τ : CutFace (liveProposals (physicalCompleteOffers N) G),
      OffShortNativeCompatibleSigma N d a b k G τ.val e) ≃
      ↥(longInjectiveActualAllTypeShape N d k B L J a b G base e hS) := by
  let T := liveProposals (physicalCompleteOffers N) G
  let X (τ : Offer) := longInjectiveOrderedCell N d k B L J a b G base τ e hS
  let Cell (τ : CutFace T) := OffShortNativeCompatibleSigma N d a b k G τ.val e
  have he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G) :=
    mem_filter.mpr ⟨hComp e.property,List.mem_toFinset.mp e.property⟩
  let F (τ : CutFace T) : Cell τ ≃ ↥(X τ.val) :=
    longInjectiveActualCompatibleSigmaEquiv N d k B L J a b G base τ.val e hS hComp hB hJ hD hLong
  let enc (z : Σ τ : CutFace T, Cell τ) :
      ↥(longInjectiveActualAllTypeShape N d k B L J a b G base e hS) :=
    ⟨(F z.1 z.2).val,mem_biUnion.mpr ⟨z.1.val,z.1.property,(F z.1 z.2).property⟩⟩
  refine Equiv.ofBijective enc ⟨?_,?_⟩
  · rintro ⟨τ,x⟩ ⟨σ,y⟩ h
    have H : (F τ x).val=(F σ y).val := congrArg Subtype.val h
    have ht : τ=σ := Subtype.ext
      ((longInjective_actual_shape_type_read N d k B L J a b G base τ.val e hS he _
          (F τ x).property).symm.trans
        ((congrArg (fun z : DegreeGateHostMarkedObject=>z.2.2) H).trans
          (longInjective_actual_shape_type_read N d k B L J a b G base σ.val e hS he _
            (F σ y).property)))
    subst σ
    have hx := (F τ).injective (Subtype.ext H)
    subst y
    rfl
  · intro z
    obtain ⟨τ,hτ,hZ⟩ := mem_biUnion.mp z.property
    let q : CutFace T := ⟨τ,hτ⟩
    let v : ↥(X q.val) := ⟨z.val,hZ⟩
    refine ⟨⟨q,(F q).symm v⟩,Subtype.ext ?_⟩
    exact congrArg (fun w : ↥(X q.val)=>w.val) ((F q).apply_symm_apply v)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
