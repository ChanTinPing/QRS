module

public import TrueFourCycleIndependentOffShortNativeCompatibleGraftMem
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- The actual compatible dependent Sigma is exactly the original
fully ordered finite length cell. The inverse is derived using the
canonical extraction, not any assumed comparison of probabilities. -/
def offShortActualCompatibleSigmaEquiv
    (N d k B L J a b : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (hComplete : G.toFinset⊆(physicalCompleteGraph N).toFinset)
    (hB : B≤k) (hJ : k+1+a+b≤J) (hD : J<d) (ha : a≤L) (hb : b≤L) :
    OffShortNativeCompatibleSigma N d a b k G τ e ≃
      {z // z∈offShortActualOrderedLengthCell N d k B L J a b G base τ e hSort} := by
  have he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G) :=
    Finset.mem_filter.mpr ⟨hComplete e.property,List.mem_toFinset.mp e.property⟩
  refine Equiv.ofBijective
    (fun x=>⟨offShortNativeCompatibleGraft N d a b k G τ e x,
      off_short_native_compatible_graft_mem N d k B L J a b G base τ e hSort
        he hB hJ hD ha hb x⟩) ⟨?_,?_⟩
  · intro x y h
    exact off_short_native_compatible_graft_injective N d a b k G τ e (congrArg Subtype.val h)
  · intro z
    obtain ⟨hUnion,hW,hV⟩ := Finset.mem_filter.mp z.property
    obtain ⟨hRoot,hτ,_,_,_,_⟩ :=
      off_short_literal_ordered_union_read N d k B L J G base τ e hSort he z.val hUnion
    have hz : (e.val,(z.val.2.1.1,z.val.2.1.2),τ)=z.val := by
      exact Prod.ext hRoot.symm (Prod.ext (Prod.eta _).symm hτ.symm)
    obtain ⟨p,D,hPort,hPT,hLen,hChain,hClean,hPL,hPR⟩ :=
      off_short_ordered_entry_gives_clean_back_port N d k B L J a b G base τ e hSort
        hComplete z.val.2.1.1 z.val.2.1.2 hW hV (hz.symm ▸ hUnion)
    let x : OffShortNativeCompatibleSigma N d a b k G τ e :=
      ⟨⟨p,hPort,hPT⟩,⟨D,hLen,hChain,hClean⟩⟩
    refine ⟨x,Subtype.ext ?_⟩
    have hGraft : offShortNativeCompatibleGraft N d a b k G τ e x =
        (e.val,(z.val.2.1.1,z.val.2.1.2),τ) :=
      Prod.ext rfl (Prod.ext (Prod.ext hPL hPR) rfl)
    exact hGraft.trans hz

theorem off_short_actual_compatible_sigma_weight
    (N d k B L J a b : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (hComplete : G.toFinset⊆(physicalCompleteGraph N).toFinset)
    (hB : B≤k) (hJ : k+1+a+b≤J) (hD : J<d) (ha : a≤L) (hb : b≤L)
    [Fintype (OffShortNativeCompatibleSigma N d a b k G τ e)] (dial : ℝ) :
    (∑ x : OffShortNativeCompatibleSigma N d a b k G τ e,
      degreeGateNativeMarkedCoefficient N d G 1 dial
        (offShortNativeCompatibleGraft N d a b k G τ e x)) =
    ∑ z∈offShortActualOrderedLengthCell N d k B L J a b G base τ e hSort,
      degreeGateNativeMarkedCoefficient N d G 1 dial z := by
  let E := offShortActualCompatibleSigmaEquiv N d k B L J a b G base τ e hSort hComplete
    hB hJ hD ha hb
  let F (z : offShortActualOrderedLengthCell N d k B L J a b G base τ e hSort) :=
    degreeGateNativeMarkedCoefficient N d G 1 dial z.val
  have h := E.sum_comp F
  rw [Finset.univ_eq_attach,Finset.sum_attach] at h
  exact h

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
