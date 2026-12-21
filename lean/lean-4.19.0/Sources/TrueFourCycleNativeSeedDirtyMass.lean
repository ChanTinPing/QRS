module

public import TrueFourCycleNativeSeedDirty
@[expose] public section

/-! On the actual accepted prefix, all marked genuine dirty terms,
including the common raw-depth failure, have total absolute budget
O(n^(3/4)). This is a bound on the left-hand true diagnostic; it is
not a statement about the right-hand declared effective cores. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.Visits
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.PrefixExpectation
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity MeasureTheory Filter Set
open scoped BigOperators Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

theorem mixedClockMass_union_le {H : Type*} {X : H→Type*} [∀ h,MeasurableSpace (X h)]
    (Q : OutcomeLaw H) (ν : ∀ h,Measure (X h))
    (hν : ∀ h,IsFiniteMeasure (ν h)) (A B : ∀ h,Set (X h)) :
    mixedClockMass Q ν (fun h => A h ∪ B h) ≤ mixedClockMass Q ν A+mixedClockMass Q ν B := by
  unfold mixedClockMass
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun h hh => ?_
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ (Q.weight_nonneg h hh)
  letI := hν h
  have hA := measure_ne_top (ν h) (A h)
  have hB := measure_ne_top (ν h) (B h)
  rw [←ENNReal.toReal_add hA hB]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hA,hB⟩) (measure_union_le _ _)

def nativeSeedDirtyMass (n : ℕ) (T : Offer)
    (roots : Fin 3→{e // e∈faceEdges T}) (horizons : Fin 3→ℝ) : ℝ :=
  let all := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let steps := lowerCommonSteps n
  let good := nativeC4Strong n
  let os (h : PrefixTrace steps) := seedDisabledCatalog all (host g h) T
  ∑ p : ↑all, mixedClockMass (prefixLaw all steps g)
    (fun h => (PriorityClockLaw.clockMeasure clockMeasure :
        Measure (OfferType (os h) × Fin 2→ℝ)))
    (fun h => {x | traceGood good 0 g h ∧
       x∈nativeSeedSixDirty n all (host g h) T p.val roots horizons})

set_option maxHeartbeats 2100000 in
theorem eventually_native_seed_dirty_mass :
    ∀ᶠ n : ℕ in atTop,∀ (T : Offer) (roots : Fin 3→{e // e∈faceEdges T})
      (horizons : Fin 3→ℝ),
      nativeSeedDirtyMass n T roots horizons≤
        2*(n:ℝ)^(-17:ℝ)+41*(n:ℝ)^(-9/4:ℝ)+(n:ℝ)^(-16:ℝ) := by
  filter_upwards [eventually_native_seed_moderate_mass,eventually_canonical_native_seed_six_overflow,
    eventually_native_seed_raw_failure native_c4_cut_a_pos.le 20,
    eventually_canonical_native_C4_handoff,eventually_ge_atTop (1:ℕ)]
    with n hMod hO hR hPhys hn
  intro T roots horizons
  let all := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let steps := lowerCommonSteps n
  let Q := prefixLaw all steps g
  let good := nativeC4Strong n
  let os (h : PrefixTrace steps) := seedDisabledCatalog all (host g h) T
  let ν (h : PrefixTrace steps) : Measure (OfferType (os h)×Fin 2→ℝ) :=
    PriorityClockLaw.clockMeasure clockMeasure
  let W (p : ↑all) (h : PrefixTrace steps) : Set (OfferType (os h)×Fin 2→ℝ) :=
    {x | traceGood good 0 g h ∧ x∈nativeSeedSixDirty n all (host g h) T p.val roots horizons}
  let A (h : PrefixTrace steps) : Set (OfferType (os h)×Fin 2→ℝ) :=
    {x | traceGood good 0 g h ∧ ¬seedSixRaw (os h) (nativeTerminalDepth n) x}
  let B (p : ↑all) (h : PrefixTrace steps) : Set (OfferType (os h)×Fin 2→ℝ) :=
    ⋃ j : Fin 41,{x | 2≤j.val ∧ traceGood good 0 g h ∧
      x∈nativeSeedSixModerate n all (host g h) T p.val roots horizons j.val}
  let C (p : ↑all) (h : PrefixTrace steps) : Set (OfferType (os h)×Fin 2→ℝ) :=
    {x | traceGood good 0 g h ∧
      x∈nativeSeedSixOverflow n all (host g h) T p.val roots horizons}
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  have hν (h : PrefixTrace steps) : IsFiniteMeasure (ν h) := by
    unfold ν PriorityClockLaw.clockMeasure
    infer_instance
  have hEq (p : ↑all) (h : PrefixTrace steps) : W p h = A h ∪ (B p h ∪ C p h) := by
    ext x
    simp only [W,A,B,C,mem_setOf_eq,mem_union,mem_iUnion,nativeSeedSixDirty]
    constructor
    · rintro ⟨hg,h|⟨j,hj,hm⟩|h⟩
      · exact Or.inl ⟨hg,h⟩
      · exact Or.inr (Or.inl ⟨j,hj,hg,hm⟩)
      · exact Or.inr (Or.inr ⟨hg,h⟩)
    · rintro (⟨hg,h⟩|⟨j,hj,hg,hm⟩|⟨hg,h⟩)
      · exact ⟨hg,Or.inl h⟩
      · exact ⟨hg,Or.inr (Or.inl ⟨j,hj,hm⟩)⟩
      · exact ⟨hg,Or.inr (Or.inr h)⟩
  have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hCard : (Fintype.card (↑all):ℝ)≤(n:ℝ)^3 := by
    rw [Fintype.card_coe]
    exact_mod_cast (completeTriangleRoster_card n)
  have hA (h : PrefixTrace steps) : (ν h (A h)).toReal≤2*(n:ℝ)^(-20:ℝ) := by
    by_cases hK : traceGood good 0 g h
    · have hEnd : nativeC4Strong n steps (host g h) := by
        simpa only [zero_add] using native_c4_trace_endpoint good h hK
      have hG := (hPhys _ hEnd.1.1.1 hEnd.1.2 (native_c4_wheels_restrict hEnd.1.1.2)).1
      simpa only [A,hK,true_and] using hR all (host g h) T hG (completeTriangleRoster_card n)
    · simp [A,hK,Real.rpow_nonneg]
  have hAS : mixedClockMass Q ν A≤2*(n:ℝ)^(-20:ℝ) := by
    unfold mixedClockMass
    calc
      _ ≤ ∑ h∈Q.outcomes,Q.weight h*(2*(n:ℝ)^(-20:ℝ)) := Finset.sum_le_sum
        (fun h hh => mul_le_mul_of_nonneg_left (hA h) (Q.weight_nonneg h hh))
      _ = _ := by rw [←Finset.sum_mul,Q.total,one_mul]
  have hAllA : (∑ _ : ↑all,mixedClockMass Q ν A)≤2*(n:ℝ)^(-17:ℝ) := by
    calc
      _ ≤ ∑ _ : ↑all,2*(n:ℝ)^(-20:ℝ) := Finset.sum_le_sum fun _ _ => hAS
      _ = (Fintype.card (↑all):ℝ)*(2*(n:ℝ)^(-20:ℝ)) := by simp
      _ ≤ (n:ℝ)^3*(2*(n:ℝ)^(-20:ℝ)) := mul_le_mul_of_nonneg_right hCard (by positivity)
      _ = _ := by rw [mul_left_comm,←Real.rpow_natCast,←Real.rpow_add hN]; congr 2; norm_num
  change (∑ p,mixedClockMass Q ν (W p))≤_
  have hEach (p : ↑all) : mixedClockMass Q ν (W p) ≤
      mixedClockMass Q ν A+(mixedClockMass Q ν (B p)+mixedClockMass Q ν (C p)) := by
    have hF : W p = (fun h => A h ∪ (B p h ∪ C p h)) := funext (hEq p)
    rw [hF]
    exact (mixedClockMass_union_le Q ν hν A (fun h => B p h ∪ C p h)).trans
      (add_le_add_left (mixedClockMass_union_le Q ν hν (B p) (C p)) _)
  refine (Finset.sum_le_sum (fun p _ => hEach p)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  have hB' : (∑ p,mixedClockMass Q ν (B p))≤41*(n:ℝ)^(-9/4:ℝ) := hMod T roots horizons
  have hC' : (∑ p,mixedClockMass Q ν (C p))≤(n:ℝ)^(-16:ℝ) := hO T roots horizons
  linarith only [hAllA,hB',hC']

end
end JSP960.TrueFourCycle

