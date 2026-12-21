module

public import TrueFourCycleActualSixModerateAnnealed
public import TrueFourCycleActualSixModerateRate
@[expose] public section

/-! Moderate genuine diagnostics on the shared accepted integer cut.
Only the actual stopped spread gate and the finite physical
configuration of the requested roots are inputs. -/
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

def moderateSixShapeConstant (a j : ℕ) : ℝ :=
  let c := 2*a+15
  let E := (2*c+2)*j+2
  let R : ℝ := (3+j+1 : ℕ)
  (((27^c)^j*2^E : ℕ):ℝ)*(R^E*(E.factorial : ℝ)*Real.exp 1)

theorem eventually_actual_six_moderate_common
    (δ : ℕ → ℝ) {u : ℝ} (hu : 0 < u)
    (hδ : ∀ᶠ n : ℕ in atTop, 0 ≤ δ n ∧ δ n ≤ (n:ℝ)^(-u))
    (a j : ℕ) (ha : a ≤ 5) (hj : 2 ≤ j) (hjC : j ≤ 40) :
    ∀ᶠ n : ℕ in atTop,
      ∀ {I Root : Type} [Fintype I] (T : Finset Offer) (g : Graph)
        (good : ℕ→Graph→Prop) (B D cap : ℕ)
        (_hCapUp : (cap:ℝ) ≤ (n:ℝ)^(1/500:ℝ))
        (seed : Finset Edge) (seen : Finset ℕ)
        (_hSize : seed.card = 3) (_hInitial : seen.card ≤ 2*seed.card)
        (_hSparse : ∀ U,(within U seed).card ≤ a*U.card)
        (_hCap : seed.card+j+2*(2*((2*a+15)*j)*(6*D)+1) ≤ cap)
        (_hTracker : InducedSpreadTracker T good cap (lowerCommonSteps n) n (lowerCommonM₀ n)
          (δ n) (lowerCommonEll n))
        (_hCanon : ∀ e∈g.toFinset, e.1<e.2),
      let steps := lowerCommonSteps n
      let d := lowerCommonD n
      ∀ (os : PrefixTrace steps → List Offer) (target : I ↪ Offer)
        (eta : ℝ) (_hEta : 0 ≤ eta) (_hEtaU : eta ≤ 1/10)
        (cfg : ∀ (_ : I) h, Option
          (ActualSixOverflowHost Root (host g h) (os h) B D n a seed seen d eta)),
      (∑ i, mixedClockMass (prefixLaw T steps g)
        (fun h => (PriorityClockLaw.clockMeasure clockMeasure :
          Measure (OfferType (os h) × Fin 2 → ℝ)))
        (fun h => {x | traceGood good 0 g h ∧ ∃ S, cfg i h = some S ∧
           (S.label S.pivot).val = target i ∧ actualSixModerate S j x}))≤(n:ℝ)^(-9/4:ℝ) := by
  have hConst : 0≤moderateSixShapeConstant a j := by unfold moderateSixShapeConstant; positivity
  filter_upwards [hδ,eventually_shared_c4_padded_corridor δ hu hδ,
    eventually_actual_six_moderate_scalar (moderateSixShapeConstant a j) hConst a j ha hj,
    native_terminal_integer_bounds,eventually_ge_atTop (12:ℕ)] with n hδn hCorr hRate hInt hn
  intro I Root _ T g good B D cap hCapUp seed seen hSize hInitial hSparse hCap hTracker hCanon
  intro steps d os target eta hEta hEtaU cfg
  let p := paddedPrefixDensity cap steps n (lowerCommonM₀ n) (δ n) (lowerCommonEll n)
  have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hEtaCut := sharedCutEta_lower_admissible.1.le
  have hEtaHalf : sharedCutEta ≤ (1:ℝ)/2 := by norm_num [sharedCutEta]
  obtain ⟨hm,_,_⟩ := integer_cut_log_and_edges hEtaCut hEtaHalf hn
  have hm' : 0<lowerCommonM₀ n-3*(steps:ℝ) := (Real.rpow_pos_of_pos hN _).trans_le hm
  have hell : 0≤lowerCommonEll n := by unfold lowerCommonEll; positivity
  obtain ⟨hSmall,hd,hRel⟩ := hCorr cap hCapUp
  have hM : 0<lowerCommonM₀ n := by
    linarith only [hm',Nat.cast_nonneg (α:=ℝ) steps]
  have hp : 0≤p := by
    unfold p paddedPrefixDensity
    exact mul_nonneg (div_nonneg hm'.le hM.le) (Real.exp_nonneg _)
  have hAnneal := actual_six_moderate_against_accepted_prefix T g good steps cap hN hm' hδn.1 hell
    hTracker hCanon hSmall B D n a j seed seen (by omega) hjC hInitial hSparse os target
    (by linarith : 0<d) hEta cfg hCap
  have hRate' := hRate p d eta hp hd hInt.2.1 hRel hEta hEtaU
  refine hAnneal.trans ?_
  refine le_trans ?_ hRate'
  apply le_of_eq
  dsimp only
  rw [hSize]
  unfold moderateSixShapeConstant moderateSixAnalytic p
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

end
end JSP960.TrueFourCycle

