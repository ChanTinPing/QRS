module

public import TrueFourCycleNativeConnectedSourceAssembly
public import TrueFourCycleTripleTelescope
@[expose] public section

/-! Identify the equal-time actual source with the physical gate
eligibility from the real marginal evolution. The catalogue is the
live set with precisely the scored triangle erased. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

theorem native_seed_disabled_finset_eq_erase (all : Finset Offer) (G : Graph) (T : Offer) :
    (seedDisabledCatalog all G T).toFinset=(liveProposals all G).erase T := by
  ext U
  simp only [List.mem_toFinset,seedDisabledCatalog,mem_trim_iff,suffixCatalog,Finset.mem_toList,
    Finset.mem_singleton,Finset.mem_erase,and_comm]

def nativeOrderedTriangleRoot (T : Offer) (j : Fin 3) : {e // e∈faceEdges T} :=
  ⟨![(T.a,T.b),(T.b,T.c),(T.a,T.c)] j,by fin_cases j <;> simp [faceEdges,Offer.edges]⟩

theorem native_ordered_triangle_root_injective (T : Offer) :
    Function.Injective (nativeOrderedTriangleRoot T) := by
  intro i j h
  have hh := congrArg Subtype.val h
  fin_cases i <;> fin_cases j <;> simp_all [nativeOrderedTriangleRoot,
    ne_of_lt T.ab,ne_of_lt T.bc,Ne.symm (ne_of_lt T.ab),Ne.symm (ne_of_lt T.bc)]

def nativeActualEqualTimeForcing (n : ℕ) (T : Offer) (s : ℝ)
    (h : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  let g := physicalCompleteGraph n
  let G := host g h
  let L := liveProposals (physicalCompleteOffers n) G
  if traceGood (nativeC4Strong n) 0 g h ∧ Eligible G T then
    gateEligibilityMean (L.erase T) G T s-
      rawResourceMarginal (L.erase T) G (T.a,T.b) s*
      rawResourceMarginal (L.erase T) G (T.b,T.c) s*
      rawResourceMarginal (L.erase T) G (T.a,T.c) s
  else 0

theorem native_actual_equal_time_forcing_is_connected (n : ℕ) (T : Offer) (s : ℝ)
    (h : PrefixTrace (lowerCommonSteps n)) :
    nativeActualEqualTimeForcing n T s h=
      nativeDisabledConnectedAtPrefix n T (nativeOrderedTriangleRoot T) (fun _=>s) h := by
  classical
  unfold nativeActualEqualTimeForcing nativeDisabledConnectedAtPrefix
  dsimp only
  split
  next _ =>
    let G := host (physicalCompleteGraph n) h
    let L := liveProposals (physicalCompleteOffers n) G
    have h (S : Finset Offer) (hS : S=L.erase T) :
        (gateEligibilityMean (L.erase T) G T s-
          rawResourceMarginal (L.erase T) G (T.a,T.b) s*
          rawResourceMarginal (L.erase T) G (T.b,T.c) s*
          rawResourceMarginal (L.erase T) G (T.a,T.c) s)=
        let label : Fin (Fintype.card S)≃S := (Fintype.equivFin _).symm
        rootTripleConnected clockMeasure
          (physicalRootFunction label G (T.a,T.b) s)
          (physicalRootFunction label G (T.b,T.c) s)
          (physicalRootFunction label G (T.a,T.c) s) := by
      subst S
      exact physicalConnected_forcing_eq_threeRoots (Fintype.equivFin _).symm G s
    exact h _ (native_seed_disabled_finset_eq_erase _ _ _)
  next _ => rfl

theorem eventually_native_actual_equal_time_source_transfer (W : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ s≤(1:ℝ),
      let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
      (∑ T∈physicalCompleteOffers n,∑ h∈Q.outcomes,Q.weight h*
          |nativeActualEqualTimeForcing n T s h-
            nativeEffectiveConnectedAtPrefix n T (nativeOrderedTriangleRoot T)
              (native_ordered_triangle_root_injective T) (fun _=>s) h|)≤
        2*(22*(n:ℝ)^(3/4:ℝ)+(n:ℝ)^(-13:ℝ)+
           (n:ℝ)^3*((59/2:ℝ)*(n:ℝ)^(-9/4:ℝ)+7*(n:ℝ)^(-19:ℝ)+186*(n:ℝ)^(-W))) := by
  filter_upwards [eventually_native_connected_to_effective_source W] with n hN
  intro s hs Q
  simp_rw [native_actual_equal_time_forcing_is_connected n]
  exact hN nativeOrderedTriangleRoot native_ordered_triangle_root_injective (fun _ _=>s) (fun _ _=>hs)

end
end JSP960.TrueFourCycle
