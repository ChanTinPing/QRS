module

public import TrueFourCycleNativeOwnedTransportAtPrefix
@[expose] public section

/-! Anneal the original physical-brace to owned-cell transport at
the same accepted integer prefix. Summing the exact error before
absorption prevents arbitrary prefix conditioning or a hidden
pointwise relative K4 assumption. -/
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

def nativeOwnedTransferCellError (n : ℕ) (T : Offer) (roots : Fin 3→{e // e∈faceEdges T})
    (t : Fin 3→ℝ) (h : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  let all := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let G := host g h
  let os := seedDisabledCatalog all G T
  if ok : traceGood (nativeC4Strong n) 0 g h ∧ Eligible G T then
    let q := nativeTerminalDepth n
    let B := 2*q
    let hi := seed_disabled_catalog_eligible all G T
    let phys : OfferType os≃Fin (Fintype.card (OfferType os)) := Fintype.equivFin _
    let r (j : Fin 3) := nativeSeedScanRoot all B ok.2 (roots j)
    let F (j : Fin 3) := physicalRootFunction phys.symm G (roots j).val (t j)
    let ν : Measure (RealKeys os Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let μ : Measure (OfferType os×Fin 2→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    |(∑ p : OfferType os,∫ x,activePassiveBrace (phys p) (F 0) (F 1) (F 2) (braceTape phys.symm x) ∂μ) -
      ∑ C∈nativeOwnedCoreRoster n q,∑ p : OfferType os,
        ∫ x,nativeOwnedCellRawScore hi T (roots 0).val C phys p q r t x ∂ν|
  else 0

theorem native_seed_cut_loss_nonnegative (n : ℕ) (all : Finset Offer) (G : Graph) (T p : Offer)
    (roots : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ) :
    0≤nativeSeedActualCutLossAt n all G T p roots t := by
  unfold nativeSeedActualCutLossAt
  dsimp only
  split <;> positivity

set_option maxHeartbeats 3500000 in
theorem eventually_native_original_to_owned_total_error :
    ∀ᶠ n : ℕ in atTop,∀ (roots : ∀ T : Offer,Fin 3→{e // e∈faceEdges T}) (t : Offer→Fin 3→ℝ),
      (∀ T,Function.Injective (roots T)) → (∀ T j,t T j≤1) →
      let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
      (∑ T∈physicalCompleteOffers n, ∑ h∈Q.outcomes,
        Q.weight h*nativeOwnedTransferCellError n T (roots T) (t T) h) ≤
        44*(n:ℝ)^(3/4:ℝ)+2*(n:ℝ)^(-13:ℝ) := by
  classical
  filter_upwards [eventually_native_seed_actual_signed_loss_all,
    eventually_seed_disabled_six_raw_failure native_c4_cut_a_pos.le 19,
    eventually_canonical_native_C4_handoff,
    eventually_native_seed_disabled_banned native_c4_cut_a_pos (by
      simpa only [sharedCutEta] using native_c4_cut_a_thin) (2+2*(17*40)),
    native_terminal_integer_bounds,eventually_ge_atTop (1:ℕ)]
    with n hOld hRaw hEnd hBan hInt hn
  intro roots t hInj ht Q
  let all := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let H := lowerCommonSteps n
  let R := (n:ℝ)^3*(2*(n:ℝ)^(-19:ℝ))
  have hNr : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hR : 0≤R := by unfold R; positivity
  have hEach (T : Offer) :
      (∑ h∈Q.outcomes,Q.weight h*nativeOwnedTransferCellError n T (roots T) (t T) h)≤
      nativeSeedActualCutLoss n T (roots T) (t T)+R := by
    unfold nativeSeedActualCutLoss
    change _≤(∑ p : ↑all,∑ h∈Q.outcomes,Q.weight h*_) + R
    rw [Finset.sum_comm,←show (∑ h∈Q.outcomes,Q.weight h*R)=R by rw [←Finset.sum_mul,Q.total,one_mul],
      ←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro h hh
    rw [←Finset.mul_sum,←mul_add]
    apply mul_le_mul_of_nonneg_left _ (Q.weight_nonneg h hh)
    let G := host g h
    let os := seedDisabledCatalog all G T
    by_cases hGood : traceGood (nativeC4Strong n) 0 g h ∧ Eligible G T
    · have hH : nativeC4Strong n H G := by
        simpa only [zero_add] using native_c4_trace_endpoint (nativeC4Strong n) h hGood.1
      have hG := (hEnd _ hH.1.1.1 hH.1.2 (native_c4_wheels_restrict hH.1.1.2)).1
      have hLoc := hBan all G hG T
      have hC := actual_true_brace_sum_to_owned_roster_at_one_prefix hG hGood.2 (roots T)
        (hInj T) (t T) (ht T) hInt.2.2.1 hLoc
      have hA (p : OfferType os) : p.val∈all :=
        hG.covers _ (seed_disabled_catalog_eligible all G T _ (List.mem_toFinset.mp p.property))
      let inc : OfferType os↪↑all := ⟨fun p=>⟨p.val,hA p⟩,fun _ _ h=>
        Subtype.ext (congrArg (fun p : ↑all => p.val) h)⟩
      have hS : (∑ p : OfferType os,nativeSeedActualCutLossAt n all G T p.val (roots T) (t T))≤
          ∑ p : ↑all,nativeSeedActualCutLossAt n all G T p.val (roots T) (t T) := by
        let w (p : ↑all) := nativeSeedActualCutLossAt n all G T p.val (roots T) (t T)
        change (∑ p : OfferType os,w (inc p))≤∑ p : ↑all,w p
        calc
          (∑ p : OfferType os,w (inc p)) = ∑ p∈Finset.univ.map inc,w p :=
            (Finset.sum_map Finset.univ inc w).symm
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _=>native_seed_cut_loss_nonnegative n all G T _ (roots T) (t T))
      have hCard : (Fintype.card (OfferType os):ℝ)≤(n:ℝ)^3 := by
        have hK := Fintype.card_le_of_injective inc inc.injective
        exact_mod_cast (hK.trans (by rw [Fintype.card_coe]; exact completeTriangleRoster_card n))
      have hTail := hRaw all G T hG (completeTriangleRoster_card n)
      have hR' : (Fintype.card (OfferType os):ℝ) *
          (((PriorityClockLaw.clockMeasure clockMeasure) : Measure (OfferType os×Fin 2→ℝ))
            {x|¬seedSixRaw os (nativeTerminalDepth n) x}).toReal≤R :=
        mul_le_mul hCard hTail ENNReal.toReal_nonneg (by positivity)
      unfold nativeOwnedTransferCellError
      dsimp only
      rw [dite_eq_left hGood]
      have hGT : traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h := hGood.1
      simp only [ite_eq_left hGT]
      exact hC.trans (add_le_add hS hR')
    · unfold nativeOwnedTransferCellError
      dsimp only
      rw [dite_eq_right hGood]
      refine add_nonneg (Finset.sum_nonneg (fun p _=>?_)) hR
      split
      · exact native_seed_cut_loss_nonnegative n all G T p.val (roots T) (t T)
      · exact le_rfl
  refine (Finset.sum_le_sum (fun T _=>hEach T)).trans ?_
  rw [Finset.sum_add_distrib]
  have hAl : ((physicalCompleteOffers n).card:ℝ)≤(n:ℝ)^3 := by
    exact_mod_cast completeTriangleRoster_card n
  have hTail : (∑ T∈physicalCompleteOffers n,R)≤2*(n:ℝ)^(-13:ℝ) := by
    rw [Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hAl hR).trans_eq ?_
    unfold R
    rw [show (n:ℝ)^3*((n:ℝ)^3*(2*(n:ℝ)^(-19:ℝ)))=2*((n:ℝ)^3*(n:ℝ)^3*(n:ℝ)^(-19:ℝ)) by ring]
    rw [←Real.rpow_natCast _ 3,←Real.rpow_add hNr,←Real.rpow_add hNr]
    norm_num
  exact add_le_add (hOld roots t ht) hTail

end
end JSP960.TrueFourCycle
