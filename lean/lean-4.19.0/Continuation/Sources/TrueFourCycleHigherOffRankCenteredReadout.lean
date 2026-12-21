module

public import TrueFourCycleHigherOffGuardedSwapDebt
public import TrueFourCycleOriginalFilteredFunctional
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open MeasureTheory
open scoped BigOperators Classical
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem higher_off_raw_clock_exact_centered_rim {n : ℕ}
    (T : Finset Offer) (g : Graph) (a b c d : Fin n) (active : Finset (Fin 4)) :
    let os := suffixCatalog T g
    let keep := fun U=> !nativeRimInternal a b c d U
    let K := (os.filter keep).toFinset
    let inc : K↪OfferType os :=
      ⟨fun u=>⟨u.val,List.mem_toFinset.mpr
        (List.mem_filter.mp (List.mem_toFinset.mp u.property)).1⟩,
        fun _ _ h=>Subtype.ext (congrArg (fun y : OfferType os => y.val) h)⟩
    let D := suffixLaw T g
    let x := nativeRimOffReadout T g a b c d
    let rim := nativeRimEdges a b c d
    (∫ y, (∏ i∈active,
        (bit (decide (rim i∈(scan g (openedOrder K.toList (rosterClock K (y ∘ inc)) 1)).1))-
          suffixMarginal D x i)) ∂(offerClock os)) =
      suffixCenteredMoment D x active := by
  intro os keep K inc D x rim
  let F : Graph→ℝ := fun G=>∏ i∈active,
    (bit (decide (rim i∈G))-suffixMarginal D x i)
  have h := masked_functional_original_suffix_rank T g keep F
  exact h

#print axioms higher_off_raw_clock_exact_centered_rim
end
end JSP960.TrueFourCycle
