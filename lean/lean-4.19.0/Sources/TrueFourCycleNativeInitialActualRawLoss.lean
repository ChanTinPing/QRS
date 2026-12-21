module

public import TrueFourCycleNativeInitialActualScore
public import TrueFourCycleNativeEffectiveRawMarkedLoss
@[expose] public section

/-! Raw-loss price on the actual prefix endpoint, for the same
master numbering and the same three live queried resources
as the guarded signed-sector score. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.AnnealFixed
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem physical_catalog_width_of_suffix_subset
    {n : ℕ} {α : ℝ} {g : Graph} {all : Finset Offer}
    (G : NativeTerminalEndpoint n α all g) (hα : 0≤α) (hn : 1≤n)
    (os : List Offer) (hSub : os.toFinset⊆(suffixCatalog all g).toFinset)
    (hw : ∀ U∈os.toFinset,Eligible g U) (e : HostEdge g) :
    ((physicalCatalog g os.toFinset hw).offers e).card≤sharedUpperRows n := by
  classical
  let S := (physicalCatalog g os.toFinset hw).offers e
  have hFin : S.image Subtype.val⊆incidence (suffixCatalog all g).toFinset e.val := by
    intro U hU
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hU
    exact Finset.mem_filter.mpr ⟨hSub p.property,((mem_physicalCatalog g os.toFinset hw p e).mp hp)⟩
  rw [←Finset.card_image_of_injective S Subtype.val_injective]
  exact (Finset.card_le_card hFin).trans (G.rows hα hn e.val)

def actualUnrestrictedInitialCoreScore {n L v a b : ℕ} {α : ℝ} {all : Finset Offer} {g : Graph}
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
  let μ : Measure (ScopeKeys g os B A.ban Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
  ∑ i : Fin d,|∫ x,activePassiveBrace i (routedBraceScore A.ban num q e₀ t₀)
    (routedBraceScore A.ban num q e₁ t₁) (routedBraceScore A.ban num q e₂ t₂) (ordinalMasterTape num x) ∂μ|

def actualInitialHostRawCutoffPrice (n : ℕ) : ℝ :=
  let row := (sharedUpperRows n:ℝ)
  let q := nativeTerminalDepth n
  (3*row+1)^q*(2*(6*row)^q/(q.factorial:ℝ))

set_option maxHeartbeats 3800000 in
theorem actual_initial_host_guard_removal {n L v a b : ℕ} {α : ℝ} {all : Finset Offer} {g : Graph}
    {T : Offer} (G : NativeTerminalEndpoint n α all g) (hα : 0≤α) (hn : 1≤n)
    (c : InitialAdditionalEdgeTemplates n L v a b)
    (hL : 2≤L) (hSeed : faceEdges T=conePathSeed v c.1.val.val)
    (hSupport : initial_extra_template_edges c⊆g.toFinset) (t₀ t₁ t₂ : ℝ) :
    |actualUnrestrictedInitialCoreScore G c hL hSeed hSupport t₀ t₁ t₂-
      actualStoppedInitialCoreScore G c hL hSeed hSupport t₀ t₁ t₂|≤
      actualInitialHostRawCutoffPrice n := by
  classical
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
  let f (i : Fin d) := fun x=>activePassiveBrace i (routedBraceScore A.ban num q e₀ t₀)
    (routedBraceScore A.ban num q e₁ t₁) (routedBraceScore A.ban num q e₂ t₂) (ordinalMasterTape num x)
  have hSup₀ : supportedFocus e₀ := by change ({A.first}:Finset (HostEdge g)).card≤1; simp
  have hSup₁ : supportedFocus e₁ := by change ({A.last}:Finset (HostEdge g)).card≤1; simp
  have hw (U : Offer) (hU : U ∈ os.toFinset) : Eligible g U :=
    seed_disabled_catalog_eligible all g T U (List.mem_toFinset.mp hU)
  let hV := actual_open_link_trim_keeps_eligibility all g T A.ban
  have hSub : os.toFinset⊆(suffixCatalog all g).toFinset := fun U hU=>
    List.mem_toFinset.mpr (((mem_trim_iff _ _ _).mp (List.mem_toFinset.mp hU)).1)
  have hSub' : (trimOffers os A.ban).toFinset⊆os.toFinset := fun U hU=>
    List.mem_toFinset.mpr (((mem_trim_iff _ _ _).mp (List.mem_toFinset.mp hU)).1)
  have h := actual_effective_brace_common_raw_guard_loss A.ban num q (sharedUpperRows n) hw hV
    (physical_catalog_width_of_suffix_subset G hα hn os hSub hw)
    (physical_catalog_width_of_suffix_subset G hα hn _ (hSub'.trans hSub) hV)
    e₀ e₁ e₂ hSup₀ hSup₁ t₀ t₁ t₂
  change |(∑ i,|∫ x,f i x ∂μ|)-(∑ i,|∫ x,clean.indicator (f i) x ∂μ|)|≤_
  rw [←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans h)
  intro i _
  exact abs_abs_sub_abs_le_abs_sub _ _

end
end JSP960.TrueFourCycle
