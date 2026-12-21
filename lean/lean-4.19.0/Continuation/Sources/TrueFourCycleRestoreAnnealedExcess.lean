module

public import TrueFourCycleRestoreWitnessIndex
public import TrueFourCycleSharedPaddedCorridor
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.PrefixExpectation
open MeasureTheory
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

abbrev restoreExternalSuffix {n : ℕ} (a b c d : Fin n) (all : Finset Offer) (g : Graph) :=
  restoreExterior (nativeRimInternal a b c d) (suffixCatalog all g)

theorem restore_external_suffix_eligible {n : ℕ} (a b c d : Fin n) (all : Finset Offer)
    (g : Graph) : ∀ T∈restoreExternalSuffix a b c d all g,Eligible g T :=
  fun T hT=>c4_suffix_catalog_eligible all g T ((restore_mem_exterior _ _ _).mp hT).1

structure RestoreRimPrefixPacket {n : ℕ} (a b c d : Fin n) (all : Finset Offer) (g : Graph)
    (F : Finset Edge) (J : ℕ) (D η : ℝ) where
  edges : Fin J ↪ HostEdge g
  edge_inside : ∀ i,(edges i).val∈restoreRimSeed g a b c d
  seed_exact : restoreRimSeed g a b c d=F
  canonical : ∀ e∈g.toFinset,e.1<e.2
  bounded : ∀ e∈g.toFinset,e.2<n
  localPrice : BannedPrivateUpper g (restoreExternalSuffix a b c d all g)
    (nativeTerminalDepth n) (nativeTerminalDepth n) D η 48

def restorePaidExcess {n : ℕ} (a b c d : Fin n) (all : Finset Offer) (g : Graph)
    (F : Finset Edge) (J : ℕ) (D η : ℝ)
    (R : RestoreRimPrefixPacket a b c d all g F J D η)
    (x : OfferType (restoreExternalSuffix a b c d all g) × Fin 1→ℝ) : Prop :=
  let os := restoreExternalSuffix a b c d all g
  let K := nativeTerminalDepth n
  let P := actualPresentation (Fin J) g os K (restore_external_suffix_eligible a b c d all g)
  Function.Injective x ∧ (¬rawOfferWalkWithin os.toFinset (rawReplicaPriority os x (fun _=>0)) K) ∧
    1≤(extraSnapshot P (restoreRimSeed g a b c d) (restoreRimVertices a b c d)
      (mixedTrace P K (restoreRimJobs R.edges K x))).card

set_option maxHeartbeats 1400000 in
/-- The actual guarded mean of the positive first-excess event, for one fixed
    rim support and one root count. No conditioning on a rare live seed,
    and no stochastic premise besides the registered padded-prefix guard. -/
theorem restore_guarded_rim_first_excess_series
    {n : ℕ} (a b c d : Fin n) (all : Finset Offer) (g : Graph)
    (good : ℕ→Graph→Prop) (steps : ℕ)
    {nn m0 δ ell : ℝ} (hn : 0<nn) (hm : 0<m0-3*(steps:ℝ)) (hδ : 0≤δ) (he : 0≤ell)
    (hTrack : InducedSpreadTracker all good (nativeTerminalWidth n) steps nn m0 δ ell)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hSpread : inducedSpreadLoss (nativeTerminalWidth n) nn ((m0-3*(steps:ℝ))/m0) δ ell≤1)
    (F : Finset Edge) (hF0 : 3≤F.card) (hF1 : F.card≤5)
    (J : ℕ) (hJ : 0<J) (hJ5 : J≤5) {D η : ℝ} (hD : 0<D) (hη : 0≤η)
    (cfg : ∀ w : PrefixTrace steps, Option (RestoreRimPrefixPacket a b c d all (host g w) F J D η)) :
    let os := fun w=>restoreExternalSuffix a b c d all (host g w)
    let p := paddedPrefixDensity (nativeTerminalWidth n) steps nn m0 δ ell
    let A := fun w : PrefixTrace steps=>{x : OfferType (os w)×Fin 1→ℝ |
      traceGood good 0 g w ∧ ∃ R,cfg w=some R ∧ restorePaidExcess a b c d all (host g w) F J D η R x}
    let α := ((2*23*J:ℕ):ℝ)*((1+η)^2*timeBudget D)
    let β := (1+2*D)^(4*23)
    let E := 2*1+23+1
    let R : ℝ := (F.card+1+1:ℕ)
    let N : ℝ := (27^3*n*J:ℕ)
    let A0 : ℝ := ((1+1)*n*27^23*(F.card+1+1)^23*2^E:ℕ)
    mixedClockMass (prefixLaw all steps g)
      (fun w=>(PriorityClockLaw.clockMeasure clockMeasure : Measure (OfferType (os w)×Fin 1→ℝ))) A ≤
      (β*p^(F.card+1+2)*A0)*(R^E*(E.factorial:ℝ)*Real.exp 1*Real.exp (Real.exp 1*(N*p^2*α))) := by
  classical
  intro os p A α β E R N A0
  let K := nativeTerminalDepth n
  have hα : 0≤α := by
    dsimp [α,timeBudget]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _)
      (div_nonneg (Real.log_nonneg (by linarith)) (by positivity)))
  have hβ : 0≤β := by unfold β; positivity
  have hWidth := restore_witness_fits_native_width n J hJ5 F hF1
  apply guarded_padded_prefix_capped_mixed_clock_series all g good steps (nativeTerminalWidth n)
    hn hm hδ he hTrack hCanon hSpread F (restoreRimVertices a b c d)
    K K n 1 23 J 1 (2*23*(J*K)+1) hWidth os ⟨0,hJ⟩ (fun _ _ _=>0) A hα hβ
  intro w _ x hx
  obtain ⟨hG,S,_,hX,hRaw,hEx⟩ := hx
  refine ⟨decide_eq_true hG,?_⟩
  have hS : 3≤(restoreRimSeed (host g w) a b c d).card := S.seed_exact.symm ▸ hF0
  have hDec := restore_actual_rim_excess_decoded a b c d all (host g w) K K J hJ le_rfl
    S.edges S.edge_inside hS S.canonical S.bounded hD hη x hX hRaw S.localPrice hEx
  have hDec' := restore_decoded_back_to_physical_roster n K K J hJ S.edges
    (restoreRimSeed (host g w) a b c d) (restoreRimVertices a b c d) x D η hDec
  rw [S.seed_exact] at hDec'
  exact hDec'

end
end JSP960.TrueFourCycle
