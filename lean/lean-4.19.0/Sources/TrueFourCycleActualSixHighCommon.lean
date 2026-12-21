module

public import TrueFourCycleActualSixHighRate
public import TrueFourCycleActualSixOverflowAnnealed
public import TrueFourCycleNativeSeedSixHost
@[expose] public section

/-! High-excess six-sweep overflow is inexpensive enough to pay even
the full cubic physical roster of pivots. The middle sector does not
pay this factor, and is handled by the separate stamped sum. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.PrefixExpectation
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity MeasureTheory Filter
open scoped BigOperators Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def actualSixHighShape : ℝ :=
  let C := 17*40
  let E := 2*40+C+1
  (((40+1)*27^C*(3+40+1)^C*2^E : ℕ):ℝ)*
    (((3+40+1:ℕ):ℝ)^E*(E.factorial:ℝ)*Real.exp 1)

private theorem actual_six_pay_factor_float (n C E R q : ℕ) (p D eta : ℝ) :
    let α := ((2*C*6 : ℕ):ℝ)*((1+eta)^2*timeBudget D)
    let β := (1+2*D)^(4*C)
    let A₀ : ℝ := ((41*n*27^C*R^C*2^E : ℕ):ℝ)
    let L : ℝ := (R:ℝ)^E*(E.factorial:ℝ)*Real.exp 1
    (β*p^q*A₀)*(L*Real.exp (Real.exp 1*(((27^3*n*6:ℕ):ℝ)*p^2*α))) =
      (((41*27^C*R^C*2^E:ℕ):ℝ)*L)*n*p^q*moderateSixAnalytic n p D eta C := by
  dsimp only [moderateSixAnalytic]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

set_option maxRecDepth 2200 in
set_option exponentiation.threshold 1500 in
set_option maxHeartbeats 1000000 in
theorem eventually_actual_six_overflow_common
    (δ : ℕ → ℝ) {u : ℝ} (hu : 0<u)
    (hδ : ∀ᶠ n : ℕ in atTop,0≤δ n ∧ δ n≤(n:ℝ)^(-u)) :
    ∀ᶠ n : ℕ in atTop, ∀ (all : Finset Offer) (g : Graph)
      (good : ℕ→Graph→Prop) (T : Offer),
      let steps := lowerCommonSteps n
      let k := nativeTerminalDepth n
      let D := lowerCommonD n
      let cap := nativeSixWidth n
      let os (h : PrefixTrace steps) := seedDisabledCatalog all (host g h) T
      ∀ (_hTrack : InducedSpreadTracker all good cap steps n (lowerCommonM₀ n) (δ n) (lowerCommonEll n))
        (_hCanon : ∀ e∈g.toFinset, e.1<e.2)
        (eta : ℝ) (_hEta : 0≤eta) (_hEtaU : eta≤1/10)
        (cfg : ∀ h, Option (ActualSixOverflowHost Unit (host g h) (os h) k k n 1
          (faceEdges T) (extraSupport (faceEdges T)) D eta)),
      mixedClockMass (prefixLaw all steps g)
        (fun h => (PriorityClockLaw.clockMeasure clockMeasure :
          Measure (OfferType (os h) × Fin 2→ℝ)))
        (fun h => {x | traceGood good 0 g h ∧ ∃ S,cfg h=some S ∧ actualSixOverflow S x}) ≤
          (n:ℝ)^(-19:ℝ) := by
  have hConst : 0≤actualSixHighShape := by
    unfold actualSixHighShape
    dsimp only
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg
      (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)) (Real.exp_nonneg _))
  filter_upwards [hδ,eventually_shared_c4_padded_corridor δ hu hδ,
    eventually_actual_six_high_scalar actualSixHighShape hConst, eventually_native_six_width,
    native_terminal_integer_bounds,eventually_ge_atTop (12:ℕ)] with n hδn hCorr hRate hW hInt hn
  intro all g good T steps k D cap os hTrack hCanon eta hEta hEtaU cfg
  let p := paddedPrefixDensity cap steps n (lowerCommonM₀ n) (δ n) (lowerCommonEll n)
  have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  obtain ⟨hm,_,_⟩ := integer_cut_log_and_edges sharedCutEta_lower_admissible.1.le
    (show sharedCutEta≤(1:ℝ)/2 by norm_num [sharedCutEta]) hn
  have hm' : 0<lowerCommonM₀ n-3*(steps:ℝ) := (Real.rpow_pos_of_pos hN _).trans_le hm
  have hM : 0<lowerCommonM₀ n := by linarith only [hm',Nat.cast_nonneg (α:=ℝ) steps]
  have hell : 0≤lowerCommonEll n := by unfold lowerCommonEll; positivity
  obtain ⟨hSmall,hD,hRel⟩ := hCorr cap hW
  have hp : 0≤p := by
    unfold p paddedPrefixDensity
    exact mul_nonneg (div_nonneg hm'.le hM.le) (Real.exp_nonneg _)
  have hAnneal := actual_six_overflow_against_accepted_prefix all g good steps cap hN hm' hδn.1 hell
    hTrack hCanon hSmall k k n 1 (faceEdges T) (extraSupport (faceEdges T)) (faceEdges_card T)
    (extraSupport_card_le _) (by simpa only [one_mul] using triangle_seed_sparsity_one T)
    os (by linarith : 0<D) hEta cfg (native_six_width_cover T n 40 le_rfl)
  have hRate' := hRate p D eta hp hD hInt.2.1 hRel hEta hEtaU
  rw [faceEdges_card] at hAnneal
  exact hAnneal.trans ((actual_six_pay_factor_float n (17*40) (2*40+17*40+1) 44 45 p D eta).le.trans hRate')

end
end JSP960.TrueFourCycle

