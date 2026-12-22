module

public import TrueFourCycleNativeTerminalHighRate
@[expose] public section

/-! Pay the high four-query branch for one fixed physical pivot and
pair on the shared accepted cut. The configurations can depend on
the prefix, but all witnesses pay the same unconditional prefix law. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookSingleSurvival.OffPathEnvelope JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.PrefixExpectation
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

set_option exponentiation.threshold 1000 in
set_option maxRecDepth 3500 in
set_option maxHeartbeats 2300000 in
theorem eventually_native_terminal_high_fixed_physical
    (δ : ℕ→ℝ) {u a : ℝ} (hu : 0<u) (ha : 0<a)
    (hδ : ∀ᶠ n : ℕ in atTop,0≤δ n ∧ δ n≤(n:ℝ)^(-u)) :
    ∀ᶠ n : ℕ in atTop,
    ∀ (T : Finset Offer) (g : Graph) (good : ℕ→Graph→Prop) (e f : Edge) (_hne : e≠f)
      (seen : Finset ℕ) (_hSeen : seen.card≤4),
    let steps := lowerCommonSteps n
    let cap := nativeTerminalWidth n
    let m₀ := lowerCommonM₀ n
    let D := lowerCommonD n
    let k := nativeTerminalDepth n
    let eta := 3*(n:ℝ)^(-a/4)
    ∀ (_hTracker : InducedSpreadTracker T good cap steps n m₀ (δ n) (lowerCommonEll n))
      (_hCanon : ∀ e∈g.toFinset,e.1<e.2)
      (os : PrefixTrace steps→List Offer)
      (cfg : ∀ h,Option (ActualFourOverflowHost Unit (host g h) (os h) k k n e f seen D eta))
      (A : ∀ h,Set (OfferType (os h)×Bool→ℝ)),
      (∀ h,∀ x∈A h, traceGood good 0 g h ∧
        ∃ C,cfg h=some C ∧ actualFourOverflow C (nativeFin2Tape x)) →
      mixedClockMass (prefixLaw T steps g) (fun _ => PriorityClockLaw.clockMeasure clockMeasure)
        A≤(n:ℝ)^(-19:ℝ) := by
  have hCast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hEta := (((tendsto_rpow_neg_atTop (show 0<a/4 by positivity)).comp hCast).const_mul (3:ℝ))
  rw [mul_zero] at hEta
  have hEtaU := hEta.eventually_le_const (show (0:ℝ)<1/10 by norm_num)
  have hK : 0≤terminalHighShapeConstant := by unfold terminalHighShapeConstant; positivity
  have hB := eventually_native_terminal_high_scalar _ hK
  have hu' := eventually_shared_c4_padded_corridor δ hu hδ
  filter_upwards [hB,hu',native_terminal_integer_bounds,hEtaU,hδ,eventually_ge_atTop (12:ℕ)]
    with n hB hCorr hX hEtaN hδN hn
  intro T g good e f hne seen hSeen steps cap m₀ D k eta hTracker hCanon os cfg A hA
  let N := (n:ℝ)
  let p := paddedPrefixDensity cap steps N m₀ (δ n) (lowerCommonEll n)
  have hN : 0<N := by change (0:ℝ)<(n:ℝ); exact_mod_cast (show 0<n by omega)
  obtain ⟨hm,_,_⟩ := integer_cut_log_and_edges sharedCutEta_lower_admissible.1.le
    (show sharedCutEta≤(1:ℝ)/2 by norm_num [sharedCutEta]) hn
  have hm' : 0<m₀-3*(steps:ℝ) :=
    (Real.rpow_pos_of_pos hN _).trans_le hm
  have hm₀ : 0<m₀ := by linarith [Nat.cast_nonneg (α:=ℝ) steps]
  have hCap := native_terminal_width_cover n e f
  obtain ⟨_,hDu,_,_,_,_,_,hWid,_,_⟩ := hX
  obtain ⟨hLoss,hD,hR⟩ := hCorr cap hWid
  have hp : 0≤p := by unfold p paddedPrefixDensity; positivity
  have heta : 0≤eta := by unfold eta; positivity
  have heta' : eta≤1/10 := by
    simpa only [eta, Function.comp_def, show -(a/4)=-a/4 by ring] using! hEtaN
  have hBound := native_four_terminal_overflow_against_prefix T g good steps cap
    hN hm' hδN.1 (show 0≤lowerCommonEll n by unfold lowerCommonEll; positivity) hTracker hCanon hLoss
    k k n e f seen hSeen os (show 0<D by linarith) heta cfg hCap A hA
  apply hBound.trans
  rw [show ({e,f}:Finset Edge).card=2 by simp [hne]]
  have hS := hB p D eta hp hD hDu hR heta heta'
  apply le_trans _ hS
  apply le_of_eq
  change (1+2*D)^(4*terminalHighC)*p^44*
    (((40+1)*n*27^terminalHighC*43^terminalHighC*2^terminalHighE:ℕ):ℝ)*
      ((43:ℝ)^terminalHighE*(terminalHighE.factorial:ℝ)*Real.exp 1*
        Real.exp (Real.exp 1*((((27^3*n*4:ℕ):ℝ))*p^2*
          (((2*terminalHighC*4:ℕ):ℝ)*((1+eta)^2*timeBudget D))))) =
      terminalHighShapeConstant*N*p^44*terminalHighAnalytic N p D eta
  unfold terminalHighShapeConstant terminalHighAnalytic N
  rw [show (((27^3*n*4:ℕ):ℝ))=(27^3:ℝ)*(n:ℝ)*4 by norm_num [Nat.cast_mul]]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add]

  generalize (terminalHighE.factorial:ℝ) = F
  generalize (27:ℝ)^terminalHighC = a0
  generalize (43:ℝ)^terminalHighC = a1
  generalize (2:ℝ)^terminalHighE = a2
  generalize (43:ℝ)^terminalHighE = a3
  ac_rfl

end
end JSP960.TrueFourCycle

