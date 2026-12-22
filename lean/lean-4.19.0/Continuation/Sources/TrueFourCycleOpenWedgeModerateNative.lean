module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeExcessNativeHost
public import TrueFourCycleOpenWedgeModerateCommon
public import TrueFourCycleCanonicalSeedSixModerate
public import TrueFourCycleNativeSeedSixHost
@[expose] public section

/-! Observable moderate six-query diagnostics under the complete initial
graph. The target pivot is an original labelled triangle, with zero
contribution if it is unavailable in the seed-disabled suffix. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.PrefixExpectation
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open JSP960.BookPrivateCavity MeasureTheory Filter
open scoped BigOperators Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def nativeOpenWedgeSeedSixModerate (n : ℕ) (all : Finset Offer) (g : Graph) (T pivot : Offer)
    (fake : Edge) (roots : Fin 3 → {e // e ∈ faceEdges T}) (horizons : Fin 3 → ℝ) (j : ℕ) :
    Set (OfferType (seedDisabledCatalog all g T)×Fin 2→ℝ) :=
  {x | ∃ (hT : Eligible (fake::g) T) (hP : pivot∈(seedDisabledCatalog all g T).toFinset),
    let os := seedDisabledCatalog all g T
    let k := nativeTerminalDepth n
    let label : Fin (Fintype.card (OfferType os)) ≃ OfferType os := (Fintype.equivFin _).symm
    let p := label.symm ⟨pivot,hP⟩
    let a := openWedgeSeedRoot k hT (roots 0)
    let b := openWedgeSeedRoot k hT (roots 1)
    let c := openWedgeSeedRoot k hT (roots 2)
    let hinit U hU := eligible_fake_cons_of_real g fake U (seed_disabled_catalog_eligible all g T U hU)
    let P := actualPresentation Unit (fake::g) os k hinit
    let jobs := actualSixCanonicalJobs hinit label p x a b c (horizons 0) (horizons 1) (horizons 2)
    Function.Injective x ∧
    (∀ pick : Offer→Fin 2,¬rawOfferWalkWithin os.toFinset (rawReplicaPriority os x pick) k) ∧
    leftDiff p (braceScanRoot P label k a (horizons 0)) (braceTape label x)≠0 ∧
    (extraSnapshot P (faceEdges T) (extraSupport (faceEdges T)) (mixedTrace P k jobs)).card=j}

theorem native_open_wedge_seed_six_moderate_mk {n : ℕ} {all : Finset Offer} {g : Graph} {T : Offer} {a eta : ℝ}
    (hG : NativeTerminalEndpoint n a all g) (fake : Edge) (hf : fake.1<fake.2) (hfn : fake.2<n) (hT : Eligible (fake::g) T)
    (roots : Fin 3 → {e // e ∈ faceEdges T}) (horizons : Fin 3 → ℝ)
    (pivot : OfferType (seedDisabledCatalog all g T))
    (hLocal : BannedPrivateUpper g (seedDisabledCatalog all g T) (nativeTerminalDepth n)
      (nativeTerminalDepth n) (lowerCommonD n) eta (2+2*(17*40)))
    (j : ℕ) (x : OfferType (seedDisabledCatalog all g T)×Fin 2→ℝ) :
    actualOpenWedgeSixModerate (nativeOpenWedgeSixHost all T hG fake hf hfn hT roots horizons pivot hLocal) j x ↔
    x ∈ nativeOpenWedgeSeedSixModerate n all g T pivot.val fake roots horizons j := by
  constructor
  · intro h
    exact ⟨hT,pivot.property,h⟩
  · rintro ⟨hT',hP,h⟩
    exact h

set_option maxHeartbeats 1700000 in
theorem eventually_canonical_native_open_wedge_seed_six_moderate (j : ℕ) (hj : 2≤j) (hJ : j≤40) :
    ∀ᶠ n : ℕ in atTop, ∀ (T : Offer) (fake : Edge) (_hf : fake.1<fake.2) (_hfn : fake.2<n)
      (roots : Fin 3 → {e // e ∈ faceEdges T}) (horizons : Fin 3 → ℝ),
      let all := physicalCompleteOffers n
      let g := physicalCompleteGraph n
      let steps := lowerCommonSteps n
      let good := nativeC4Strong n
      let os (h : PrefixTrace steps) := seedDisabledCatalog all (host g h) T
      (∑ p : ↑all, mixedClockMass (prefixLaw all steps g)
        (fun h => (PriorityClockLaw.clockMeasure clockMeasure :
           Measure (OfferType (os h) × Fin 2→ℝ)))
        (fun h => {x | traceGood good 0 g h ∧
          x ∈ nativeOpenWedgeSeedSixModerate n all (host g h) T p.val fake roots horizons j})) ≤ (n:ℝ)^(-7/4:ℝ) := by
  let a := nativeC4CutA
  let δ (n : ℕ) := (n:ℝ)^(-a)
  have ha : 0<a := native_c4_cut_a_pos
  have hThin : a≤2*(1/10000000000:ℝ) := by
    simpa only [sharedCutEta] using native_c4_cut_a_thin
  have hM := eventually_actual_open_wedge_six_moderate_common δ (show 0<a/4 by positivity) (canonical_row_delta_eventual ha)
    1 j (by decide) hj hJ
  have hB := eventually_native_seed_disabled_banned ha hThin (2+2*(17*40))
  have hEta := ((tendsto_rpow_neg_atTop (show 0<a/4 by positivity)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)).const_mul 3
  rw [mul_zero] at hEta
  have hEtaU := hEta.eventually_lt_const (by norm_num : (0:ℝ)<1/10)
  filter_upwards [hM,hB,hEtaU,eventually_native_six_width,eventually_native_c4_base_data,
    eventually_canonical_native_C4_handoff,eventually_ge_atTop (12:ℕ)]
    with n hMod hBan hEtaN hWidth hBase hPhys hn
  intro T fake hf hfn roots horizons all g steps good os
  let cap := nativeSixWidth n
  let d := lowerCommonD n
  let k := nativeTerminalDepth n
  let eta := 3*(n:ℝ)^(-a/4)
  let ν (h : PrefixTrace steps) : Measure (OfferType (os h)×Fin 2→ℝ) :=
    PriorityClockLaw.clockMeasure clockMeasure
  let legal (p : ↑all) (h : PrefixTrace steps) :=
    traceGood good 0 g h ∧ Eligible (fake::host g h) T ∧ p.val∈(os h).toFinset
  have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  obtain ⟨hMass,_,_⟩ := integer_cut_log_and_edges sharedCutEta_lower_admissible.1.le
    (show sharedCutEta≤(1:ℝ)/2 by norm_num [sharedCutEta]) hn
  have hm : 0<lowerCommonM₀ n-3*(steps:ℝ) := (Real.rpow_pos_of_pos hN _).trans_le hMass
  have hTrack := shared_c4_induced_tracker_all_caps cap all g (nativeC4Base n) hBase hm
  have hEnd (h : PrefixTrace steps) (hh : traceGood good 0 g h) :
      NativeTerminalEndpoint n a all (host g h) := by
    have hh' : nativeC4Strong n steps (host g h) := by
      simpa only [zero_add] using native_c4_trace_endpoint good h hh
    exact (hPhys _ hh'.1.1.1 hh'.1.2 (native_c4_wheels_restrict hh'.1.1.2)).1
  let build (p : ↑all) (h : PrefixTrace steps) (hl : legal p h) :=
    nativeOpenWedgeSixHost all T (hEnd h hl.1) fake hf hfn hl.2.1 roots horizons ⟨p.val,hl.2.2⟩
      (hBan all _ (hEnd h hl.1) T)
  let cfg (p : ↑all) (h : PrefixTrace steps) := if hl : legal p h then some (build p h hl) else none
  let target : (↑all) ↪ Offer := ⟨Subtype.val,Subtype.val_injective⟩
  have hCanon : ∀ e∈g.toFinset,e.1<e.2 := fun e he =>
    ((completeInitial_mem n e.1 e.2).mp (List.mem_toFinset.mp he)).1
  have hEta' : eta≤1/10 := by simpa only [eta,Function.comp_apply,show -(a/4)=-a/4 by ring] using hEtaN.le
  have hA := hMod all g good fake k k cap hWidth (faceEdges T) (extraSupport (faceEdges T))
    (faceEdges_card T) (extraSupport_card_le _) (by simpa only [one_mul] using triangle_seed_sparsity_one T)
    (native_six_width_cover T n j hJ) hTrack hCanon os target eta (by positivity) hEta' cfg
  refine le_trans ?_ hA
  apply Finset.sum_le_sum
  intro p _
  unfold mixedClockMass
  apply Finset.sum_le_sum
  intro h hh
  apply mul_le_mul_of_nonneg_left _ ((prefixLaw all steps g).weight_nonneg h hh)
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let : IsProbabilityMeasure (ν h) := by unfold ν PriorityClockLaw.clockMeasure; infer_instance
  apply ENNReal.toReal_mono (measure_ne_top (ν h) _)
  apply measure_mono
  intro x hx
  obtain ⟨hg,hx⟩ := hx
  have hold := hx
  obtain ⟨hT,hp,_⟩ := hx
  let hl : legal p h := ⟨hg,hT,hp⟩
  refine ⟨hg,build p h hl,dite_eq_left hl,?_,?_⟩
  · change ((Fintype.equivFin (OfferType (os h))).symm
      (Fintype.equivFin (OfferType (os h)) ⟨p.val,hp⟩)).val=p.val
    rw [Equiv.symm_apply_apply]
  · exact (native_open_wedge_seed_six_moderate_mk (hEnd h hg) fake hf hfn hT roots horizons ⟨p.val,hp⟩
      (hBan all _ (hEnd h hg) T) j x).mpr hold

end
end JSP960.TrueFourCycle

