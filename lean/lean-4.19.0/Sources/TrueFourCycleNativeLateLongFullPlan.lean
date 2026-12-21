module

public import TrueFourCycleNativeLateLongPlanCodec
public import TrueFourCycleNativeLateLongExteriorAlphabet
public import TrueFourCycleNativeRoutedBrace
@[expose] public section

/-! The complete additional finite code for a long exterior
chart can be used in a dependent prefix sum: it does not
depend on the actual labels of the old marked endpoints. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
variable {Q : Type*} {d : ℕ}

abbrev LongExteriorPlans (seed : Finset Edge) (L : ℕ) :=
  longExteriorAlphabet seed × LongConeNamedPlan L × (Fin 20→Fin 6) × Bool × Bool

theorem long_exterior_plans_card (seed : Finset Edge) (L : ℕ) :
    Fintype.card (LongExteriorPlans seed L)=4*6^20*(42*seed.card)*23^L := by
  unfold LongExteriorPlans
  simp only [Fintype.card_prod,long_exterior_alphabet_card,arbitrarily_long_cone_named_plan_count,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Fintype.card_coe]
  ring

def cappedExteriorPhaseIndex (M : Finset Edge) (hM : M.card≤20) : M↪Fin 20 :=
  (Fintype.equivFin ↑M).toEmbedding.trans
    (Fin.castLEEmb (show Fintype.card ↑M≤20 by simpa only [Fintype.card_coe] using hM))

def decodeExteriorOldPhase (M : Finset Edge) (hM : M.card≤20)
    (p : Fin 20→Fin 6) (i : M) : Fin 6 := p (cappedExteriorPhaseIndex M hM i)

theorem capped_exterior_phase_decoding_surjective (M : Finset Edge)
    (hM : M.card≤20) (p : M→Fin 6) :
    ∃ c : Fin 20→Fin 6,decodeExteriorOldPhase M hM c=p := by
  classical
  let e := cappedExteriorPhaseIndex M hM
  let c (j : Fin 20) := if h : ∃ i : M,e i=j then p h.choose else 0
  refine ⟨c,?_⟩
  funext i
  let h : ∃ z : M,e z=e i := ⟨i,rfl⟩
  change (if h : ∃ z : M,e z=e i then p h.choose else 0)=p i
  rw [dif_pos h]
  exact congrArg p (e.injective h.choose_spec)

def fixedExteriorFreshSelector (num : Q≃Fin d) (pivot : Fin d)
    (sf sp : Bool) (leg : Bool) : Q→Bool :=
  if leg then scopedFullSelector num pivot sf
  else scopedPrefixSelector num (if sp then pivot.val else pivot.val+1)

theorem fixed_exterior_fresh_selector_recovers_two_actual_legs
    (num : Q≃Fin d) (pivot : Fin d) (sf sp : Bool) (sel : Bool→Q→Bool)
    (hF : sel true=scopedFullSelector num pivot sf)
    (hP : sel false=scopedPrefixSelector num (if sp then pivot.val else pivot.val+1)) :
    sel=fixedExteriorFreshSelector num pivot sf sp := by
  funext j
  cases j
  · exact hP
  · exact hF

end
end JSP960.TrueFourCycle

