module

public import TrueFourCycleNativeOwnedAnnealedTransfer
public import TrueFourCycleNativeConeRosterCover
public import TrueFourCycleNativeTetraCanonicalAggregate
@[expose] public section

/-! The bounded finite native transfer, before any analytic signed
summation. On the original accepted-prefix law the conditional
half-brace sum can be replaced by the exact heterogeneous packed
effective open-cone and tetra cells. -/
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

def nativePhysicalHalfBraceAtPrefix (n : ℕ) (T : Offer)
    (roots : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ)
    (h : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  let all := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let G := host g h
  let os := seedDisabledCatalog all G T
  if traceGood (nativeC4Strong n) 0 g h ∧ Eligible G T then
    let phys : OfferType os≃Fin (Fintype.card (OfferType os)) := Fintype.equivFin _
    let F (j : Fin 3) := physicalRootFunction phys.symm G (roots j).val (t j)
    let μ : Measure (OfferType os×Fin 2→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    (1/2:ℝ)*∑ p : OfferType os,∫ x,activePassiveBrace (phys p)
      (F 0) (F 1) (F 2) (braceTape phys.symm x) ∂μ
  else 0

def nativeOwnedHalfBraceAtPrefix (n : ℕ) (T : Offer)
    (roots : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ)
    (h : PrefixTrace (lowerCommonSteps n)) : OwnedMarkedCore→ℝ
  | .cone v _ xs=>nativeConeCanonicalOwnCell n T v xs roots t h
  | .tetra z=>nativeTetraCanonicalOwnCell n T z roots t h

def nativeEffectiveHalfBraceAtPrefix (n : ℕ) (T : Offer)
    (roots : Fin 3→{e // e∈faceEdges T}) (hRoots : Function.Injective roots) (t : Fin 3→ℝ)
    (h : PrefixTrace (lowerCommonSteps n)) : OwnedMarkedCore→ℝ
  | .cone v _ xs=>nativeConeCanonicalEffectiveCell n T v xs roots t h
  | .tetra z=>nativeTetraCanonicalEffectiveCell n T z roots hRoots t h

theorem native_physical_minus_owned_half_exact (n : ℕ) (T : Offer)
    (roots : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ)
    (h : PrefixTrace (lowerCommonSteps n)) :
    |nativePhysicalHalfBraceAtPrefix n T roots t h-
        ∑ C∈nativeOwnedCoreRoster n (nativeTerminalDepth n),nativeOwnedHalfBraceAtPrefix n T roots t h C|=
      (1/2:ℝ)*nativeOwnedTransferCellError n T roots t h := by
  classical
  let g := physicalCompleteGraph n
  let G := host g h
  let all := physicalCompleteOffers n
  let os := seedDisabledCatalog all G T
  let q := nativeTerminalDepth n
  let hi := seed_disabled_catalog_eligible all G T
  let phys : OfferType os≃Fin (Fintype.card (OfferType os)) := Fintype.equivFin _
  unfold nativePhysicalHalfBraceAtPrefix nativeOwnedTransferCellError
  dsimp only
  by_cases hGood : traceGood (nativeC4Strong n) 0 g h ∧ Eligible G T
  · rw [ite_eq_left hGood,dite_eq_left hGood]
    have hC (C : OwnedMarkedCore) : nativeOwnedHalfBraceAtPrefix n T roots t h C=
      (1/2:ℝ)*∑ p : OfferType os,∫ x,nativeOwnedCellRawScore hi T (roots 0).val C phys p q
        (fun j=>nativeSeedScanRoot all (2*q) hGood.2 (roots j)) t x
        ∂(PriorityClockLaw.clockMeasure clockMeasure) := by
      cases C <;>
        simp only [nativeOwnedHalfBraceAtPrefix,nativeConeCanonicalOwnCell,
          nativeTetraCanonicalOwnCell,g,G,all,q,os,phys,ite_eq_left hGood.1,dite_eq_left hGood.2]
    simp_rw [hC,←Finset.mul_sum,←mul_sub,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
    rfl
  · rw [ite_eq_right hGood,dite_eq_right hGood]
    have hC (C : OwnedMarkedCore) : nativeOwnedHalfBraceAtPrefix n T roots t h C=0 := by
      by_cases hh : traceGood (nativeC4Strong n) 0 g h
      · have hN : ¬Eligible G T := fun hT=>hGood ⟨hh,hT⟩
        cases C <;> simp only [nativeOwnedHalfBraceAtPrefix,nativeConeCanonicalOwnCell,
          nativeTetraCanonicalOwnCell,g,G,ite_eq_left hh,dite_eq_right hN]
      · cases C <;> simp only [nativeOwnedHalfBraceAtPrefix,nativeConeCanonicalOwnCell,
          nativeTetraCanonicalOwnCell,g,ite_eq_right hh]
    simp [hC]

def nativeOwnedTetraCellError (n : ℕ) (T : Offer)
    (roots : Fin 3→{e // e∈faceEdges T}) (hRoots : Function.Injective roots) (t : Fin 3→ℝ)
    (h : PrefixTrace (lowerCommonSteps n)) : OwnedMarkedCore→ℝ
  | .cone _ _ _=>0
  | .tetra z=>|nativeTetraCanonicalOwnCell n T z roots t h-
      nativeTetraCanonicalEffectiveCell n T z roots hRoots t h|

theorem native_roster_tetra_mem_lt {n q z : ℕ}
    (h : OwnedMarkedCore.tetra z∈nativeOwnedCoreRoster n q) : z<n := by
  classical
  unfold nativeOwnedCoreRoster at h
  rcases Finset.mem_union.mp h with h|h
  · obtain ⟨_,_,h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨_,_,h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨_,_,h⟩ := Finset.mem_image.mp h
    cases h
  · obtain ⟨z',hz',he⟩ := Finset.mem_image.mp h
    cases he
    exact Finset.mem_range.mp hz'

set_option maxHeartbeats 25000000 in
theorem eventually_native_full_roster_effective_error (W : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ (T : Offer) (roots : Fin 3→{e // e∈faceEdges T})
      (hRoots : Function.Injective roots) (t : Fin 3→ℝ),
      let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
      let q := nativeTerminalDepth n
      T∈physicalCompleteOffers n → (∀ j,t j≤1) →
      (∑ h∈Q.outcomes,Q.weight h*
        |(∑ C∈nativeOwnedCoreRoster n q,nativeOwnedHalfBraceAtPrefix n T roots t h C)-
          ∑ C∈nativeOwnedCoreRoster n q,nativeEffectiveHalfBraceAtPrefix n T roots hRoots t h C|)≤
        (59/2:ℝ)*(n:ℝ)^(-9/4:ℝ)+7*(n:ℝ)^(-19:ℝ)+186*(n:ℝ)^(-W) := by
  classical
  filter_upwards [eventually_native_owned_open_roster_annealed W,
    eventually_native_owned_tetra_roster_annealed W] with n hOpen hTetra
  intro T roots hRoots t Q q hIn ht
  let S := nativeOwnedCoreRoster n q
  let openErr := nativeOwnedOpenCellError n T roots t
  let tetraErr := nativeOwnedTetraCellError n T roots hRoots t
  let w (C : OwnedMarkedCore) := ∑ h∈Q.outcomes,Q.weight h*tetraErr h C
  have hTB (a : ℕ) (ha : a∈faceVerts T) : a<n :=
    Finset.mem_range.mp ((mem_physicalCompleteOffers.mp hIn) ha)
  have hW (C : OwnedMarkedCore) : 0≤w C := by
    unfold w
    apply Finset.sum_nonneg
    intro h hh
    apply mul_nonneg (Q.weight_nonneg h hh)
    cases C <;> simp [tetraErr,nativeOwnedTetraCellError]
  have hCov (C : OwnedMarkedCore) (hC : C∈S) (hPos : w C≠0) :
      ∃ z∈(Finset.univ : Finset (Fin n)),OwnedMarkedCore.tetra z.val=C := by
    cases C with
    | cone _ _ _=>exfalso; exact hPos (by simp [w,tetraErr,nativeOwnedTetraCellError])
    | tetra z =>
      exact ⟨⟨z,native_roster_tetra_mem_lt hC⟩,Finset.mem_univ _,rfl⟩
  have hT :
      (∑ C∈S,w C)≤(5/2:ℝ)*(n:ℝ)^(-9/4:ℝ)+7*(n:ℝ)^(-19:ℝ)+24*(n:ℝ)^(-W) :=
    (native_sum_le_sum_finite_cover S Finset.univ
      (fun z : Fin n=>OwnedMarkedCore.tetra z.val) w hW hCov).trans
      (hTetra T roots hRoots t hTB ht)
  have hO := hOpen T roots t hRoots ht
  have hEach (h : PrefixTrace (lowerCommonSteps n)) :
      |(∑ C∈S,nativeOwnedHalfBraceAtPrefix n T roots t h C)-
          ∑ C∈S,nativeEffectiveHalfBraceAtPrefix n T roots hRoots t h C|≤
      ∑ C∈S,(openErr h C+tetraErr h C) := by
    rw [←Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    apply Finset.sum_congr rfl
    intro C _
    cases C <;> simp [openErr,tetraErr,nativeOwnedOpenCellError,nativeOwnedTetraCellError,
      nativeOwnedHalfBraceAtPrefix,nativeEffectiveHalfBraceAtPrefix]
  calc
    _≤∑ h∈Q.outcomes,Q.weight h*∑ C∈S,(openErr h C+tetraErr h C) :=
      Finset.sum_le_sum (fun h hh=>mul_le_mul_of_nonneg_left (hEach h) (Q.weight_nonneg h hh))
    _=(∑ C∈S,∑ h∈Q.outcomes,Q.weight h*openErr h C)+(∑ C∈S,w C) := by
      simp only [Finset.mul_sum,mul_add]
      rw [Finset.sum_comm]
      simp only [Finset.sum_add_distrib,w]
    _≤_ := (add_le_add hO hT).trans_eq (by ring)

set_option maxHeartbeats 18000000 in
theorem eventually_native_physical_to_effective_half_brace (W : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ (roots : ∀ T : Offer,Fin 3→{e // e∈faceEdges T})
      (hRoots : ∀ T,Function.Injective (roots T)) (t : Offer→Fin 3→ℝ),
      let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
      let q := nativeTerminalDepth n
      (∀ T j,t T j≤1) →
      (∑ T∈physicalCompleteOffers n,∑ h∈Q.outcomes,Q.weight h*
        |nativePhysicalHalfBraceAtPrefix n T (roots T) (t T) h-
          ∑ C∈nativeOwnedCoreRoster n q,
            nativeEffectiveHalfBraceAtPrefix n T (roots T) (hRoots T) (t T) h C|)≤
           22*(n:ℝ)^(3/4:ℝ)+(n:ℝ)^(-13:ℝ)+
           (n:ℝ)^3*((59/2:ℝ)*(n:ℝ)^(-9/4:ℝ)+7*(n:ℝ)^(-19:ℝ)+186*(n:ℝ)^(-W)) := by
  classical
  filter_upwards [eventually_native_original_to_owned_total_error,
    eventually_native_full_roster_effective_error W] with n hOwn hEffective
  intro roots hRoots t Q q ht
  let S := nativeOwnedCoreRoster n q
  let F (T : Offer) (h : PrefixTrace (lowerCommonSteps n)) :=
    nativePhysicalHalfBraceAtPrefix n T (roots T) (t T) h
  let O (T : Offer) (h : PrefixTrace (lowerCommonSteps n)) :=
    ∑ C∈S,nativeOwnedHalfBraceAtPrefix n T (roots T) (t T) h C
  let E (T : Offer) (h : PrefixTrace (lowerCommonSteps n)) :=
    ∑ C∈S,nativeEffectiveHalfBraceAtPrefix n T (roots T) (hRoots T) (t T) h C
  let C := (59/2:ℝ)*(n:ℝ)^(-9/4:ℝ)+7*(n:ℝ)^(-19:ℝ)+186*(n:ℝ)^(-W)
  have hEach (T : Offer) (h : PrefixTrace (lowerCommonSteps n)) :
      |F T h-E T h|≤(1/2:ℝ)*nativeOwnedTransferCellError n T (roots T) (t T) h+|O T h-E T h| := by
    rw [←native_physical_minus_owned_half_exact n T (roots T) (t T) h]
    change |F T h-E T h|≤|F T h-O T h|+|O T h-E T h|
    convert abs_add_le (F T h-O T h) (O T h-E T h) using 2
    ring
  have hBound :
      (∑ T∈physicalCompleteOffers n,∑ h∈Q.outcomes,Q.weight h*|O T h-E T h|)≤(n:ℝ)^3*C := by
    have hCard : ((physicalCompleteOffers n).card:ℝ)≤(n:ℝ)^3 := by
      exact_mod_cast completeTriangleRoster_card n
    refine (Finset.sum_le_sum (g:=fun _=>C)
      (fun T hT=>hEffective T (roots T) (hRoots T) (t T) hT (ht T))).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hCard (by unfold C; positivity)
  calc
    _≤∑ T∈physicalCompleteOffers n,∑ h∈Q.outcomes,
        Q.weight h*((1/2:ℝ)*nativeOwnedTransferCellError n T (roots T) (t T) h+|O T h-E T h|) :=
      Finset.sum_le_sum (fun T _=>Finset.sum_le_sum
        (fun h hh=>mul_le_mul_of_nonneg_left (hEach T h) (Q.weight_nonneg h hh)))
    _=(1/2:ℝ)*(∑ T∈physicalCompleteOffers n,∑ h∈Q.outcomes,
        Q.weight h*nativeOwnedTransferCellError n T (roots T) (t T) h)+
        (∑ T∈physicalCompleteOffers n,∑ h∈Q.outcomes,Q.weight h*|O T h-E T h|) := by
      simp only [mul_add,Finset.sum_add_distrib,mul_left_comm,Finset.mul_sum]
    _≤_ := (add_le_add (mul_le_mul_of_nonneg_left (hOwn roots t hRoots ht) (by norm_num)) hBound).trans_eq
      (by unfold C; ring)

end
end JSP960.TrueFourCycle
