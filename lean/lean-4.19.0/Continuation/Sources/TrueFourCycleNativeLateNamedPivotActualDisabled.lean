module

public import TrueFourCycleNativeLateNamedPivotActual
public import TrueFourCycleNativeLateLongDisabledRows
public import TrueFourCycleNativeTetraNamedSeed
public import TrueFourCycleCanonicalSeedSixOverflow
@[expose] public section

/-! Tetra named-marker exterior on the original accepted-prefix
law, with the seed face disabled in the actual suffix catalogue
and logical capacity twice the query depth. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.PrefixExpectation
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open JSP960.BookPrivateCavity MeasureTheory Filter
open scoped Topology BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

abbrev TetraNativeDisabledCfg (n : ℕ) (T₀ : Offer) (V : TetraNativeV n) :=
  let all := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let steps := lowerCommonSteps n
  let os (h : PrefixTrace steps) := seedDisabledCatalog all (host g h) T₀
  let k := nativeTerminalDepth n
  let eta := 3*(n:ℝ)^(-nativeC4CutA/4)
  ∀ h, Option (TetraNamedPivotHost Unit (host g h) (os h) (2*k) k n (tetraNamedSeed V.val) V.val
    (lowerCommonD n) eta)

def tetraNamedDisabledPrefixMass (n : ℕ) (T₀ : Offer) (V : TetraNativeV n) (cfg : TetraNativeDisabledCfg n T₀ V) : ℝ :=
  let all := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let steps := lowerCommonSteps n
  let os (h : PrefixTrace steps) := seedDisabledCatalog all (host g h) T₀
  mixedClockMass (prefixLaw all steps g)
    (fun h => (PriorityClockLaw.clockMeasure clockMeasure :
      Measure (OfferType (os h) × Fin 2→ℝ)))
    (fun h => {x | traceGood (nativeC4Strong n) 0 g h ∧ ∃ S,cfg h=some S ∧ tetraNamedRawLoss S x})

set_option maxHeartbeats 2200000 in
theorem eventually_native_tetra_named_disabled_sum (J : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (T₀ : Offer) (V : Fin n→TetraNativeV n) (cfg : ∀ i : Fin n, Fin J→TetraNativeDisabledCfg n T₀ (V i)),
      (∑ i : Fin n,∑ j : Fin J,tetraNamedDisabledPrefixMass n T₀ (V i) (cfg i j)) ≤
      (J:ℝ)*(n:ℝ)^(-9/4:ℝ) := by
  let a := nativeC4CutA
  let δ (n : ℕ) := (n:ℝ)^(-a)
  have ha : 0<a := native_c4_cut_a_pos
  have hδ := canonical_row_delta_eventual ha
  have hEta := ((tendsto_rpow_neg_atTop (show 0<a/4 by positivity)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)).const_mul 3
  rw [mul_zero] at hEta
  have hEtaU := hEta.eventually_lt_const (by norm_num : (0:ℝ)<1/10)
  filter_upwards [hδ,eventually_shared_c4_padded_corridor δ (show 0<a/4 by positivity) hδ,
    eventually_tetra_named_cap_scalar,eventually_native_six_width,
    native_terminal_integer_bounds,hEtaU,eventually_native_c4_base_data,eventually_ge_atTop (12:ℕ)]
    with n hδn hCorr hRate hW hInt hEtaN hBase hn
  intro T₀ V cfg
  let all := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let H := lowerCommonSteps n
  let good := nativeC4Strong n
  let os (h : PrefixTrace H) := seedDisabledCatalog all (host g h) T₀
  let k := nativeTerminalDepth n
  let eta := 3*(n:ℝ)^(-a/4)
  let cap := nativeSixWidth n
  let d := lowerCommonD n
  let p := paddedPrefixDensity cap H n (lowerCommonM₀ n) (δ n) (lowerCommonEll n)
  have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  obtain ⟨hm,_,_⟩ := integer_cut_log_and_edges sharedCutEta_lower_admissible.1.le
    (show sharedCutEta≤(1:ℝ)/2 by norm_num [sharedCutEta]) hn
  have hm' : 0<lowerCommonM₀ n-3*(H:ℝ) := (Real.rpow_pos_of_pos hN _).trans_le hm
  have hM : 0<lowerCommonM₀ n := by linarith only [hm',Nat.cast_nonneg (α:=ℝ) H]
  have hell : 0≤lowerCommonEll n := by unfold lowerCommonEll; positivity
  have hTrack := shared_c4_induced_tracker_all_caps cap all g (nativeC4Base n) hBase hm'
  have hCanon : ∀ e∈g.toFinset,e.1<e.2 := fun e he =>
    ((completeInitial_mem n e.1 e.2).mp (List.mem_toFinset.mp he)).1
  have hEta' : eta≤1/10 := by
    simpa only [eta,Function.comp_apply,show -(a/4)=-a/4 by ring] using hEtaN.le
  obtain ⟨hSmall,hD,hRel⟩ := hCorr cap hW
  have hp : 0≤p := by
    unfold p paddedPrefixDensity
    exact mul_nonneg (div_nonneg hm'.le hM.le) (Real.exp_nonneg _)
  let R := tetraNamedCapConstant*(n:ℝ)*p^9*moderateSixAnalytic n p d eta 19
  have hEach (i : Fin n) (j : Fin J) : tetraNamedDisabledPrefixMass n T₀ (V i) (cfg i j) ≤ R := by
    have hSix := tetraNamedSeed_card (V i).val (V i).property.1
    have hInit : (V i).val.card≤2*(tetraNamedSeed (V i).val).card := by
      rw [hSix,(V i).property.1]
      decide
    have hCap : (tetraNamedSeed (V i).val).card+1+2*(2*19*(6*k)+1)≤cap := by
      rw [hSix]
      unfold cap nativeSixWidth
      dsimp only [k]
      omega
    exact tetra_named_raw_loss_against_accepted_prefix all g good H cap hN hm' hδn.1 hell hTrack hCanon
      hSmall (2*k) k n (by omega) (tetraNamedSeed (V i).val) (V i).val hSix hInit
      (tetraNamedSeed_sparse (V i).val (V i).property.1.le) os (by linarith : 0<d)
      (by positivity : 0≤eta) (cfg i j) hCap
  calc
    _ ≤ ∑ _ : Fin n,∑ _ : Fin J,R :=
      Finset.sum_le_sum (fun i _=> Finset.sum_le_sum (fun j _=> hEach i j))
    _ = (J:ℝ)*((n:ℝ)*R) := by simp [mul_left_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hRate p d eta hp hD hInt.2.1 hRel (by positivity) hEta') (by positivity)

end
end JSP960.TrueFourCycle
