module

public import TrueFourCycleNativeInitialCombinedSeries
public import TrueFourCycleNativeInitialPlantRoster
public import TrueFourCycleNativeInitialEndpointRows
public import TrueFourCycleNativeInitialFixedHostSigned
@[expose] public section

/-! Wire the exact historical prefix gate to the stopped signed
brace, without conditioning the prefix law on its diagnostic.
The summand is zero outside its own complete preplant event. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.AnnealFixed
open JSP960.BookSingleSurvival.IntegerCut
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def actualInitialSignedHostPrice (L q row : ℕ) (D : ℝ) : ℝ :=
  ∑ k : Fin (q+1),(4*5^L*(3*L+2)*(3*row)^k.val : ℕ) *
    (D^3*((L+k.val+1:ℕ):ℝ)^3*((48*paidWindowMass D 1)^(L+k.val)/((L+k.val).factorial:ℝ)))

theorem actualInitialSignedHostPrice_nonneg (L q row : ℕ) {D : ℝ} (hD : 65536≤D) :
    0≤actualInitialSignedHostPrice L q row D := by
  have ht : 0≤48*paidWindowMass D 1 := (actual_initial_chart_clock_parameter hD).1.le
  have hD' : 0≤D := by linarith
  unfold actualInitialSignedHostPrice
  exact Finset.sum_nonneg (fun _ _=>by positivity)

def actualStoppedInitialCoreScore {n L v a b : ℕ} {α : ℝ} {all : Finset Offer} {g : Graph}
    {T : Offer} (G : NativeTerminalEndpoint n α all g) (c : InitialAdditionalEdgeTemplates n L v a b)
    (hL : 2≤L) (hSeed : faceEdges T=conePathSeed v c.1.val.val)
    (hSupport : initial_extra_template_edges c⊆g.toFinset) (t₀ t₁ t₂ : ℝ) : ℝ :=
  let A := actual_planted_open_link G c hL hSeed hSupport
  let os := seedDisabledCatalog all g T
  let q := nativeTerminalDepth n
  let B := q+q
  let d := Fintype.card (EffectiveScopedBase g os B A.ban)
  let num : EffectiveScopedBase g os B A.ban≃Fin d := Fintype.equivFin _
  let e₀ : Call Unit g os B := rootCall () {A.first}
  let e₁ : Call Unit g os B := rootCall () {A.last}
  let e₂ : Call Unit g os B := rootCall () {A.close}
  let clean := actualEffectiveInitialGuard A.ban q e₀ e₁ t₀ t₁
  let μ : Measure (ScopeKeys g os B A.ban Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
  ∑ i : Fin d,|∫ x,clean.indicator (fun x=>activePassiveBrace i
    (routedBraceScore A.ban num q e₀ t₀) (routedBraceScore A.ban num q e₁ t₁)
    (routedBraceScore A.ban num q e₂ t₂) (ordinalMasterTape num x)) x ∂μ|

set_option maxHeartbeats 4400000 in
theorem eventually_actual_initial_host_core_score {α : ℝ} (hα : 0<α)
    (hThin : α≤2*(1/10000000000:ℝ)) :
    ∀ᶠ n : ℕ in atTop,∀ {L v a b : ℕ} {all : Finset Offer} {g : Graph}
      {T : Offer} (G : NativeTerminalEndpoint n α all g) (c : InitialAdditionalEdgeTemplates n L v a b)
      (hL : 2≤L) (hSeed : faceEdges T=conePathSeed v c.1.val.val)
      (hSupport : initial_extra_template_edges c⊆g.toFinset) (t₀ t₁ t₂ : ℝ),
      actualStoppedInitialCoreScore G c hL hSeed hSupport t₀ t₁ t₂≤
        actualInitialSignedHostPrice L (nativeTerminalDepth n) (sharedUpperRows n) (lowerCommonD n) := by
  have Dlarge : ∀ᶠ n : ℕ in atTop,65536≤lowerCommonD n := by
    have hη := sharedCutEta_lower_admissible
    have hN := (tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop (show 0<2*sharedCutEta by linarith [hη.1])).eventually_ge_atTop 65536))
    filter_upwards [hN,eventually_ge_atTop (12:ℕ)] with n hn h12
    exact hn.trans (integer_cut_polynomial_corridor hη.1.le (by norm_num [sharedCutEta]) h12).2.2.1
  filter_upwards [eventually_native_actual_open_link_rows hα hThin,Dlarge,
    native_terminal_integer_bounds] with n hRows hD hNumeric
  intro L v a b all g T G c hL hSeed hSupport t₀ t₁ t₂
  let A := actual_planted_open_link G c hL hSeed hSupport
  let os := seedDisabledCatalog all g T
  let q := nativeTerminalDepth n
  let B := q+q
  let d := Fintype.card (EffectiveScopedBase g os B A.ban)
  let num : EffectiveScopedBase g os B A.ban≃Fin d := Fintype.equivFin _
  obtain ⟨hWidth,hO,hS⟩ := hRows all g G T L v c.1.val.val c.1.property
    (fun j=>(A.offers j).val) A.vertices A.ban (fun U _ hU=>(A.mem_ban U).mp hU)
  have h := fixed_host_actual_stopped_initial_signed_integral_sum (Root:=Unit)
    (seed_disabled_catalog_eligible all g T) A.ban v c.1.val.val c.1.property hL A.offers A.vertices
    (fun U _=>A.mem_ban U) num q le_rfl A.first A.last A.close A.first_eq A.last_eq A.close_eq
    () () () t₀ t₁ t₂ (actual_open_link_trim_keeps_eligibility all g T A.ban)
    (sharedUpperRows n) hNumeric.2.2.2.1 hWidth (lowerCommonD n) hD hO (hS B (by unfold B; omega))
  exact h

def actualPrefixInitialStoppedScore (n : ℕ) (α : ℝ) (all : Finset Offer) (g : Graph)
    (good : ℕ→Graph→Prop) (T : Offer) (steps L v a b : ℕ)
    (t₀ t₁ t₂ : ℝ) (c : InitialAdditionalEdgeTemplates n L v a b) (w : PrefixTrace steps) : ℝ := by
  classical
  exact if h : 2≤L ∧ faceEdges T=conePathSeed v c.1.val.val ∧
      bareSeed (host g) (fun w=>decide (traceGood good 0 g w)) (initial_extra_template_edges c) w=true ∧
      NativeTerminalEndpoint n α all (host g w) then
    actualStoppedInitialCoreScore h.2.2.2 c h.1 h.2.1 ((by simpa [bareSeed] using h.2.2.1 : traceGood good 0 g w ∧
      initial_extra_template_edges c⊆(host g w).toFinset).2) t₀ t₁ t₂
  else 0

end
end JSP960.TrueFourCycle
