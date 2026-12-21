module

-- Unverified adjacent-OFF threshold-one specialization of the actual capped series.
public import TrueFourCycleHigherOffActualMaskedClockTail
public import TrueFourCycleAdjacentOneExcessActualCell
public import TrueFourCycleSharedPaddedCorridor
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.OffPathEnvelope JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Filter MeasureTheory
open scoped Classical Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem eventually_adjacent_native_paid_first_excess_cell :
    ∀ᶠ n : ℕ in atTop,
      let T := physicalCompleteOffers n
      let g := physicalCompleteGraph n
      let H := lowerCommonSteps n
      let k := nativeTerminalDepth n
      let width := nativeTerminalWidth n
      let d := lowerCommonD n
      let eta := 3*(n:ℝ)^(-nativeC4CutA/4)
      let δ := (n:ℝ)^(-nativeC4CutA)
      let p := paddedPrefixDensity width H n (lowerCommonM₀ n) δ (lowerCommonEll n)
      ∀ (seen : Finset ℕ), seen.card≤4 →
      ∀ (seed : Finset Edge), 0<seed.card → seen.card≤2*seed.card → seed.card≤16 →
      (∀ e∈seed,e.2∈seen) →
      ∀ (s : ℕ), s≤4 → ∀ (rim : Fin s→Edge), (∀ i,rim i∈seed) →
      ∀ _fallback : Fin (s+s),
      let os (h : PrefixTrace H) := higherOffNativeRoster T (host g h) seen
      let ini (h : PrefixTrace H) := higher_off_native_roster_eligible T (host g h) seen
      let root (h : PrefixTrace H) (i : Fin s) : Call Unit (host g h) (os h) k :=
        higherOffNativeSingleton k (rim i)
      let X (h : PrefixTrace H) := OfferType (os h)×Fin (s+1)→ℝ
      let A (h : PrefixTrace H) : Set (X h) := {x |
        traceGood (nativeC4Strong n) 0 g h ∧ higherOffActualForecastGood n (host g h)=true ∧
        seed=within seen (host g h).toFinset ∧ higherOffTerminalClockGate k x ∧
        1≤(extraSnapshot (actualPresentation Unit (host g h) (os h) k (ini h)) seed seen
          (mixedTrace (actualPresentation Unit (host g h) (os h) k (ini h))
            k (higherOffPhysicalJobs (root h) x))).card}
      let C := 23
      let J := s+s
      let E := C+3
      let α := ((2*C*J:ℕ):ℝ)*((1+eta)^2*timeBudget d)
      let β := (1+2*d)^(4*C)
      let R : ℝ := (seed.card+1+1:ℕ)
      let N : ℝ := (27^3*n*J:ℕ)
      let A₀ : ℝ := (2*n*27^C*(seed.card+1+1)^C*2^E:ℕ)
      mixedClockMass (prefixLaw T H g) (fun h=>(PriorityClockLaw.clockMeasure clockMeasure :
        Measure (X h))) A ≤
        (β*p^(seed.card+1+2)*A₀)*(R^E*(E.factorial:ℝ)*Real.exp 1*
          Real.exp (Real.exp 1*(N*p^2*α))) := by
  have hpadded := eventually_shared_c4_padded_corridor (fun n=>(n:ℝ)^(-nativeC4CutA))
    (show 0<nativeC4CutA/4 by have := native_c4_cut_a_pos; positivity)
    (canonical_row_delta_eventual native_c4_cut_a_pos)
  filter_upwards [eventually_higher_off_native_fixed_cell_actual_inputs,
    eventually_higher_off_original_good_prefix 0 (by norm_num) 94,
    hpadded,native_terminal_integer_bounds,eventually_ge_atTop (12:ℕ)]
    with n hInputs hG hPad hInteger hn
  intro T g H k width d eta δ p seen hSeen seed hSeedPos hInitial hSize hSeedEnds s hs rim hRim fallback
    os ini root X A C J E α β R N A₀
  have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  obtain ⟨hM,_,_⟩ := integer_cut_log_and_edges sharedCutEta_lower_admissible.1.le
    (show sharedCutEta≤(1:ℝ)/2 by norm_num [sharedCutEta]) hn
  have hm : 0<lowerCommonM₀ n-3*(H:ℝ) := (Real.rpow_pos_of_pos hN _).trans_le hM
  obtain ⟨_,_,_,_,_,_,_,hWidth,_,_⟩ := hInteger
  obtain ⟨hLoss,hd,_⟩ := hPad width hWidth
  have hCanon : ∀ e∈g.toFinset,e.1<e.2 :=
    fun e he=>(completeInitial_mem n e.1 e.2).mp (List.mem_toFinset.mp he) |>.1
  apply adjacent_paid_actual_fixed_cell T g (nativeC4Strong n) H width hN hm
    (by positivity) (by unfold lowerCommonEll; positivity) (hG.2.1 width) hCanon hLoss
    seed seen k k n 4 s
    (fun U=>by
      have hSub : within U seed⊆U ×ˢ seen := by
        intro e he
        obtain ⟨hF,hU,_⟩ := Finset.mem_filter.mp he
        exact Finset.mem_product.mpr ⟨hU,hSeedEnds e hF⟩
      calc
        _ ≤ (U ×ˢ seen).card := Finset.card_le_card hSub
        _ = U.card*seen.card := Finset.card_product _ _
        _ ≤ 4*U.card := by rw [Nat.mul_comm 4]; exact Nat.mul_le_mul_left _ hSeen) hInitial hSeedPos fallback
    (by
      have hw := higher_off_fixed_cell_fits_native_width n s seed.card hs hSize
      change seed.card+1+2*(2*23*((s+s)*k)+1)≤width
      calc
        _ ≤ seed.card+2+2*(2*46*((s+s)*k)+1) := by omega
        _ ≤ _ := hw)
    (show 0<d by linarith) (by positivity) os ini root A
  intro h _ x hx
  obtain ⟨hKeep,_,hSeed,hClock,hFull⟩ := hx
  obtain ⟨hList,hRoot,hCan,hBound,hPrice⟩ :=
    hInputs h seen seed s rim hKeep hSeen hSeed hRim
  exact ⟨hKeep,hSeed,(fun U hU=>(hList U hU).2),
    (fun i=>(hRoot i).1),(fun i=>(hRoot i).2.1),(fun i=>(hRoot i).2.2.1),
    (fun i=>(hRoot i).2.2.2),hCan,hBound,(fun ban hBan=>hPrice ban (fun e he=>(hBan e he).trans (by decide))),hClock.1,hClock.2.2,hFull⟩

#print axioms eventually_adjacent_native_paid_first_excess_cell
end
end JSP960.TrueFourCycle
