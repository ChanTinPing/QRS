module

-- Uncompiled expected occupied diagonal numerator at the actual common cut.
public import TrueFourCycleHigherOffNativeAllBinsEndpoint
public import TrueFourCycleAdjacentOccupiedPaidBin
public import TrueFourCycleAdjacentOneExcessNativeRate
public import TrueFourCycleAdjacentOccupiedLiteral
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.GlobalRankLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.CodegreeMomentAssembly
open Filter Finset MeasureTheory Set
open scoped BigOperators Topology Classical
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem eventually_adjacent_occupied_native_numerator_from_pad
    (hp : ∀ᶠ n : ℕ in atTop,
      0≤higherOffNativePad n ∧ higherOffNativePad n≤(n:ℝ)^(-49/100:ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      mean (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
        (fun w=>if higherOffNativeKeep n w then
          |prefixAdjacentOccupiedNumerator n (host (physicalCompleteGraph n) w)| else 0) ≤
        2048*(n:ℝ)^(121/100:ℝ) := by
  filter_upwards [hp,eventually_higher_off_native_density_and_capacity,
    eventually_higher_off_native_fixed_cell_actual_inputs,
    eventually_adjacent_native_paid_first_excess_cell_rate,
    eventually_higher_off_actual_masked_clock_tail 10,eventually_ge_atTop (1:ℕ)]
    with n hPad hDensity hInput hPay hRaw hn
  let T := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let H := lowerCommonSteps n
  let keep := higherOffNativeKeep n
  have hCanon (w : PrefixTrace H) : Canonical (host g w) := by
    apply actual_accepted_prefix_host_canonical
    intro e he
    exact (completeInitial_mem n e.1 e.2).mp he |>.1
  have hg : g.Nodup := Finset.nodup_toList _
  have hKeepPair (w : PrefixTrace H) (hw : keep w=true) :
      traceGood (nativeC4Strong n) 0 g w ∧ higherOffActualForecastGood n (host g w)=true := by
    simpa [keep,higherOffNativeKeep,g] using hw
  apply adjacent_occupied_native_guarded_numerator_of_paid_bins n hn keep
    hCanon
  intro v bin
  let S := bin.1
  let seed := bin.2.image (higherOffSixEdges v)
  let seen := higherOffSeen v
  by_cases hd : distinctCycle v.1 v.2.1 v.2.2.1 v.2.2.2
  · by_cases ha : S=({0,1}:Finset (Fin 4))
    · by_cases hOcc : adjacentOccupiedInCell v seed
      · by_cases hl : S⊆higherOffCellLive v seed
        · obtain ⟨c,hSeen,hRim,hInj⟩ := higher_off_corners_finite_geometry v hd
          let l : Fin S.card ≃ S := (S.orderIsoOfFin rfl).toEquiv
          let rim (i : Fin S.card) := nativeRimEdges v.1 v.2.1 v.2.2.1 v.2.2.2 (l i).val
          have hS2 : 2≤S.card := by rw [ha]; decide
          have hS4 : S.card≤4 := by
            simpa using Finset.card_le_univ S
          have hr : S.card≤seed.card := higher_off_native_live_seed_card v seed S hInj hl
          have hSeen4 : seen.card≤4 := by
            change (higherOffSeen v).card≤4
            rw [←hSeen,Finset.card_map,Finset.card_univ,Fintype.card_fin]
          have hr6 : seed.card≤6 :=
            Finset.card_image_le.trans (by simpa using Finset.card_le_univ bin.2)
          have hEnd (e : Edge) (he : e∈seed) : e.2∈seen := by
            obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
            have hh (a b : ℕ) (ha : a∈seen) (hb : b∈seen) : (edge a b).2∈seen := by
              rcases le_total a b with h|h
              · simpa only [edge_of_le h] using hb
              · simpa only [edge_comm a b,edge_of_le h] using ha
            fin_cases j <;> exact hh _ _ (by simp [seen,higherOffSeen]) (by simp [seen,higherOffSeen])
          have hLive (i : Fin S.card) : rim i∈seed :=
            (Finset.mem_filter.mp (hl (l i).property)).2
          let fallback : Fin (S.card+S.card) := ⟨0,by omega⟩
          have hA := hPay seen hSeen4 seed (by omega) (by omega) (by omega)
            hEnd S.card hS4 rim hLive fallback
          apply adjacent_occupied_native_one_paid_bin n hn (higherOffNativePad n) hPad v bin
            hd ha c hSeen hRim seed rfl hOcc hl l
          · intro w hw
            exact ⟨hCanon w,host_nodup g hg w,(hDensity _ (hCanon w) (hKeepPair w hw).2).1,
              (hDensity _ (hCanon w) (hKeepPair w hw).2).2.1⟩
          · intro w hw
            have hI := hInput w seen seed S.card rim (hKeepPair w hw.1).1 hSeen4 hw.2 hLive
            exact ⟨fun i=>(hI.2.1 i).2.2.2, by
              change (higherOffNativeRoster T (host g w) (higherOffSeen v)).Nodup
              rw [higher_off_same_native_bin_roster]
              exact (suffixCatalog_nodup T (host g w)).filter _⟩
          · simpa [higherOffNativeKeep,higherOffNativePad, Bool.and_eq_true, and_assoc] using hA
          · intro w hw
            exact hRaw w (hKeepPair w hw.1).1 seen hSeen4 (S.card+1) (by omega) (by omega)
        · have hZero (w : PrefixTrace H) :
              adjacentOccupiedLiteralBinContribution n (host g w) (higherOffNativeCell (host g w)) v bin=0 := by
            by_cases hb : bin.2=higherOffNativeCell (host g w) v
            · have hs : seed=within seen (host g w).toFinset := by
                rw [show seed=bin.2.image (higherOffSixEdges v) from rfl,hb]
                exact higher_off_induced_cell_exact _ _ (hCanon w)
              have hOccW : adjacentOccupiedInCell v
                  ((higherOffNativeCell (host g w) v).image (higherOffSixEdges v)) := by
                rw [←hb]
                exact hOcc
              simpa [adjacentOccupiedLiteralBinContribution,hd,ha,hb,hOccW,seed,S] using
                higher_off_missing_active_actual_cell_zero T (host g w) v seed hs S hl
                  (nativePrefixMeanDensity n (host g w))
            · simp [adjacentOccupiedLiteralBinContribution,hb]
          let F (w : PrefixTrace H) := if keep w = true then
            |adjacentOccupiedLiteralBinContribution n (host g w) (higherOffNativeCell (host g w)) v bin|
            else 0
          have hF (w : PrefixTrace H) : F w=0 := by
            simp only [F,hZero w,abs_zero,ite_self]
          have hzMean : mean (prefixLaw T H g) F=0 := by
            unfold mean
            apply Finset.sum_eq_zero
            intro w _
            rw [hF w,mul_zero]
          change mean (prefixLaw T H g) F≤_
          rw [hzMean]
          positivity
      · simpa [adjacentOccupiedLiteralBinContribution,seed,hOcc,mean] using
          (show (0:ℝ)≤2*(n:ℝ)^(-279/100:ℝ) by positivity)
    · simp [adjacentOccupiedLiteralBinContribution,S,ha,mean]
      positivity
  · simp [adjacentOccupiedLiteralBinContribution,hd,mean]
    positivity

#print axioms eventually_adjacent_occupied_native_numerator_from_pad
end
end JSP960.TrueFourCycle
