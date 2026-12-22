module

public import TrueFourCycleNativeLateNamedPivotEffectiveActual
public import TrueFourCycleNativeLateNamedPivotActualDisabled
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

def tetraNamedEffectiveDisabledPrefixMass (n : ℕ) (T₀ : Offer) (V : TetraNativeV n) (cfg : TetraNativeDisabledCfg n T₀ V) : ℝ :=
  let all := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let steps := lowerCommonSteps n
  let os (h : PrefixTrace steps) := seedDisabledCatalog all (host g h) T₀
  let Q := prefixLaw all steps g
  ∑ h ∈ Q.outcomes, Q.weight h *
    if traceGood (nativeC4Strong n) 0 g h then
      match cfg h with
      | none => 0
      | some S =>
        ((PriorityClockLaw.clockMeasure clockMeasure)
          (tetraNamedEffectiveStop S (tetraNamedBan (tetraNamedSeed V.val) (os h)))).toReal
    else 0

theorem eventually_seed_disabled_six_raw_failure {a : ℝ} (ha : 0≤a) (q : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ (all : Finset Offer) (G : Graph) (T₀ : Offer),
      NativeTerminalEndpoint n a all G → all.card≤n^3 →
      let os := seedDisabledCatalog all G T₀
      let ν : Measure (OfferType os×Fin 2→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
      (ν {x | ¬seedSixRaw os (nativeTerminalDepth n) x}).toReal≤2*(n:ℝ)^(-q) := by
  filter_upwards [native_terminal_integer_bounds,eventually_native_terminal_raw_after_candidates q,
    eventually_ge_atTop (1:ℕ)] with n hI hRate hn
  intro all G T₀ hG hCard os ν
  let k := nativeTerminalDepth n
  let b := sharedUpperRows n
  obtain ⟨_,_,hk,hb,_,_,_,_,_,_⟩ := hI
  have hsub : os.toFinset⊆(suffixCatalog all G).toFinset := fun U hU=>
    List.mem_toFinset.mpr ((mem_trim_iff _ _ _).mp (List.mem_toFinset.mp hU)).1
  have hOs : os.toFinset.card≤n^3 := by
    refine (Finset.card_le_card hsub).trans ?_
    rw [show (suffixCatalog all G).toFinset=liveProposals all G by simp [suffixCatalog]]
    exact (Finset.card_filter_le _ _).trans hCard
  have hOsR : (os.toFinset.card:ℝ)≤(n:ℝ)^3 := by exact_mod_cast hOs
  have hRows (e : Edge) : (incidence os.toFinset e).card≤b :=
    (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hG.rows ha hn e)
  have hMass := native_terminal_clock_gate_failure os k b hk hb hRows
  have hp : (nativeFin2Tape ⁻¹' {x | ¬seedSixRaw os k x}) ⊆
      {x | ¬nativeTerminalClockGate k x} := by
    intro r hr h
    exact hr ⟨nativeFin2Tape_injective r h.1,h.2.2⟩
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let : IsProbabilityMeasure
      (PriorityClockLaw.clockMeasure clockMeasure : Measure (OfferType os×Bool→ℝ)) := by
    unfold PriorityClockLaw.clockMeasure
    infer_instance
  change ((PriorityClockLaw.clockMeasure clockMeasure : Measure (OfferType os×Fin 2→ℝ))
    {x | ¬seedSixRaw os k x}).toReal ≤ _
  rw [←nativeFin2Tape_measure_preimage os]
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hp)).trans (hMass.trans ?_)
  have hW := mul_le_mul_of_nonneg_right hOsR
    (show 0≤(6*(b:ℝ))^k/(k.factorial:ℝ) by positivity)
  rw [mul_div_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hW.trans hRate) (by norm_num)

set_option maxHeartbeats 5000000 in
theorem eventually_native_tetra_named_disabled_effective_sum (J : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ (T₀ : Offer) (V : Fin n→TetraNativeV n) (cfg : ∀ i : Fin n, Fin J→TetraNativeDisabledCfg n T₀ (V i)),
      (∑ i : Fin n,∑ j : Fin J,tetraNamedEffectiveDisabledPrefixMass n T₀ (V i) (cfg i j)) ≤
      (J:ℝ)*((n:ℝ)^(-9/4:ℝ)+2*(n:ℝ)^(-19:ℝ)) := by
  filter_upwards [eventually_native_tetra_named_disabled_sum J,
    eventually_seed_disabled_six_raw_failure native_c4_cut_a_pos.le 20,
    eventually_canonical_native_C4_handoff,native_terminal_integer_bounds,eventually_ge_atTop (1:ℕ)]
    with n hCap hRaw hPhys hInt hn
  intro T₀ V cfg
  let all := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let H := lowerCommonSteps n
  let good := nativeC4Strong n
  let os (h : PrefixTrace H) := seedDisabledCatalog all (host g h) T₀
  let k := nativeTerminalDepth n
  let Q := prefixLaw all H g
  let ν (h : PrefixTrace H) : Measure (OfferType (os h)×Fin 2→ℝ) :=
    PriorityClockLaw.clockMeasure clockMeasure
  obtain ⟨_,_,hk,_,_,_,_,_,_,_⟩ := hInt
  have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hEach (i : Fin n) (j : Fin J) :
      tetraNamedEffectiveDisabledPrefixMass n T₀ (V i) (cfg i j)≤
        tetraNamedDisabledPrefixMass n T₀ (V i) (cfg i j)+2*(n:ℝ)^(-20:ℝ) := by
    unfold tetraNamedEffectiveDisabledPrefixMass tetraNamedDisabledPrefixMass mixedClockMass
    change (∑ h∈Q.outcomes,Q.weight h * _) ≤ (∑ h∈Q.outcomes,Q.weight h * _) + _
    rw [←show (∑ h∈Q.outcomes,Q.weight h*(2*(n:ℝ)^(-20:ℝ)))=2*(n:ℝ)^(-20:ℝ) by
      rw [← Finset.sum_mul,Q.total,one_mul],←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro h hh
    rw [←mul_add]
    apply mul_le_mul_of_nonneg_left _ (Q.weight_nonneg h hh)
    by_cases hG : traceGood good 0 g h
    · rw [ite_eq_left hG]
      have hEnd : nativeC4Strong n H (host g h) := by
        simpa only [zero_add] using native_c4_trace_endpoint good h hG
      have hHost : NativeTerminalEndpoint n nativeC4CutA all (host g h) :=
        (hPhys _ hEnd.1.1.1 hEnd.1.2 (native_c4_wheels_restrict hEnd.1.1.2)).1
      cases hEq : cfg i j h with
      | none => exact add_nonneg ENNReal.toReal_nonneg (by positivity)
      | some S =>
        have hx := tetra_named_effective_stop_le_raw_cap_and_depth S
          (tetraNamedBan (tetraNamedSeed (V i).val) (os h)) (by omega) (by omega)
          (fun _ hT=>mem_tetraNamedBan hT)
        have hGH : traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h := hG
        simpa only [hEq,hGH,true_and,Option.some.injEq,exists_eq_left'] using hx.trans
          (add_le_add_right (hRaw all (host g h) T₀ hHost (completeTriangleRoster_card n)) _)
    · rw [ite_eq_right hG]
      exact add_nonneg ENNReal.toReal_nonneg (by positivity)
  refine (Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>hEach i j))).trans ?_
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hPow : (n:ℝ)*((J:ℝ)*(2*(n:ℝ)^(-20:ℝ)))=(J:ℝ)*(2*(n:ℝ)^(-19:ℝ)) := by
    rw [show (n:ℝ)*((J:ℝ)*(2*(n:ℝ)^(-20:ℝ)))=(J:ℝ)*(2*((n:ℝ)*(n:ℝ)^(-20:ℝ))) by ring]
    have hAt : (n:ℝ)*(n:ℝ)^(-20:ℝ)=(n:ℝ)^(-19:ℝ) := by
      calc
        _ = (n:ℝ)^(1:ℝ)*(n:ℝ)^(-20:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [←Real.rpow_add hN]; norm_num
    rw [hAt]
  rw [hPow,mul_add]
  exact add_le_add_left (hCap T₀ V cfg) _

end
end JSP960.TrueFourCycle
