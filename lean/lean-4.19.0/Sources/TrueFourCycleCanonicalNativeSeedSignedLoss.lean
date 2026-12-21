module

public import TrueFourCycleNativeSeedSignedDiscard
@[expose] public section

/-! Actual signed three-root cutoff on the shared integer handoff.
After summing every placed seed and pivot, the error is o(n). It
pays all genuine dirty terms; comparing the surviving terms with
independent branches attached to the declared core is separate. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.PrefixExpectation
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity MeasureTheory Filter Set
open scoped BigOperators Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def nativeSeedActualCutLossAt (n : ℕ) (all : Finset Offer) (g : Graph) (T p : Offer)
    (roots : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ) : ℝ :=
  let os := seedDisabledCatalog all g T
  let k := nativeTerminalDepth n
  let eta := 3*(n:ℝ)^(-nativeC4CutA/4)
  if ok : NativeTerminalEndpoint n nativeC4CutA all g ∧ Eligible g T ∧
      p∈os.toFinset ∧ BannedPrivateUpper g os k k (lowerCommonD n) eta (2+2*(17*40)) then
    let ν : Measure (OfferType os×Fin 2→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let A := nativeSeedSixHost all T ok.1 ok.2.1 roots t ⟨p,ok.2.2.1⟩ ok.2.2.2
    let F (j : Fin 3) := physicalRootFunction A.label g (roots j).val (t j)
    let f := fun x => activePassiveBrace A.pivot (F 0) (F 1) (F 2) (braceTape A.label x)
    |(∫ x,f x ∂ν)-(∫ x,(actualSixClean A).indicator f x ∂ν)|
  else 0

theorem native_seed_actual_cut_loss_at_le (n : ℕ) (all : Finset Offer) (g : Graph) (T p : Offer)
    (roots : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ) (ht : ∀ j,t j≤1) :
    let os := seedDisabledCatalog all g T
    let ν : Measure (OfferType os×Fin 2→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    nativeSeedActualCutLossAt n all g T p roots t≤
      (ν (nativeSeedSixDirty n all g T p roots t)).toReal := by
  intro os ν
  unfold nativeSeedActualCutLossAt
  dsimp only
  split
  · rename_i ok
    exact native_seed_true_signed_discard ok.1 ok.2.1 roots t ht ⟨p,ok.2.2.1⟩ ok.2.2.2
  · exact ENNReal.toReal_nonneg

def nativeSeedActualCutLoss (n : ℕ) (T : Offer) (roots : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ) : ℝ :=
  let all := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let Q := prefixLaw all (lowerCommonSteps n) g
  ∑ p : ↑all,∑ h∈Q.outcomes,Q.weight h *
      (if traceGood (nativeC4Strong n) 0 g h then nativeSeedActualCutLossAt n all (host g h) T p.val roots t else 0)

theorem native_seed_actual_cut_loss_le_dirty (n : ℕ) (T : Offer)
    (roots : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ) (ht : ∀ j,t j≤1) :
    nativeSeedActualCutLoss n T roots t ≤ nativeSeedDirtyMass n T roots t := by
  unfold nativeSeedActualCutLoss nativeSeedDirtyMass mixedClockMass
  dsimp only
  apply Finset.sum_le_sum
  intro p _
  apply Finset.sum_le_sum
  intro h hh
  apply mul_le_mul_of_nonneg_left _ ((prefixLaw _ _ _).weight_nonneg h hh)
  by_cases hGood : traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h
  · simpa only [hGood,if_pos,true_and] using native_seed_actual_cut_loss_at_le n
      (physicalCompleteOffers n) (host (physicalCompleteGraph n) h) T p.val roots t ht
  · simpa only [hGood,if_neg,false_and] using (ENNReal.toReal_nonneg :
      0 ≤ ((PriorityClockLaw.clockMeasure clockMeasure :
        Measure (OfferType (seedDisabledCatalog (physicalCompleteOffers n)
          (host (physicalCompleteGraph n) h) T)×Fin 2→ℝ)) {x | False}).toReal)

theorem eventually_native_seed_actual_signed_loss_all :
    ∀ᶠ n : ℕ in atTop,
      ∀ (roots : ∀ T : Offer,Fin 3→{e // e∈faceEdges T}) (t : Offer→Fin 3→ℝ), (∀ T j,t T j≤1) →
      (∑ T∈physicalCompleteOffers n,nativeSeedActualCutLoss n T (roots T) (t T)) ≤
        44*(n:ℝ)^(3/4:ℝ) := by
  filter_upwards [eventually_native_seed_dirty_mass,eventually_ge_atTop (1:ℕ)] with n hM hn
  intro roots t ht
  have hN1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hN : (0:ℝ)<n := by linarith
  have hCard : ((physicalCompleteOffers n).card:ℝ)≤(n:ℝ)^3 := by
    exact_mod_cast (completeTriangleRoster_card n)
  have hR₁ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (-17:ℝ)≤-9/4)
  have hR₂ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (-16:ℝ)≤-9/4)
  have hEach (T : Offer) : nativeSeedActualCutLoss n T (roots T) (t T)≤44*(n:ℝ)^(-9/4:ℝ) := by
    have hB := (native_seed_actual_cut_loss_le_dirty n T (roots T) (t T) (ht T)).trans (hM T (roots T) (t T))
    linarith only [hB,hR₁,hR₂]
  calc
    _ ≤ ∑ _∈physicalCompleteOffers n,44*(n:ℝ)^(-9/4:ℝ) :=
      Finset.sum_le_sum (fun T _ => hEach T)
    _ = ((physicalCompleteOffers n).card:ℝ)*(44*(n:ℝ)^(-9/4:ℝ)) := by simp
    _ ≤ (n:ℝ)^3*(44*(n:ℝ)^(-9/4:ℝ)) := mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = _ := by rw [mul_left_comm,←Real.rpow_natCast,←Real.rpow_add hN]; congr 2; norm_num

end
end JSP960.TrueFourCycle

