module

public import TrueFourCycleNativeLatePhysicalRowsCalibration
public import TrueFourCycleNativeInitialEndpointRows
@[expose] public section

/-! Open-cone physical catalogues globally suppress the planted
triangle in addition to the chart trim. This consumes at most
one more removed candidate in every true row. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming Filter Set
open scoped Topology ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem native_omitting_seed_adds_at_most_one_trim_per_row
    (all : Finset Offer) (g : Graph) (T : Offer) (ban : Finset Offer) (e : Edge) :
    let full := suffixCatalog all g
    let os := seedDisabledCatalog all g T
    let sub := trimOffers os ban
    (incidence (full.toFinset\sub.toFinset) e).card ≤
      (incidence (os.toFinset\sub.toFinset) e).card+1 := by
  classical
  intro full os sub
  have hS : incidence (full.toFinset\sub.toFinset) e ⊆
      insert T (incidence (os.toFinset\sub.toFinset) e) := by
    intro U hU
    obtain ⟨hmem,he⟩ := Finset.mem_filter.mp hU
    obtain ⟨hFull,hOut⟩ := Finset.mem_sdiff.mp hmem
    by_cases hEq : U=T
    · exact Finset.mem_insert.mpr (Or.inl hEq)
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
        ⟨List.mem_toFinset.mpr ((mem_trim_iff _ _ _).mpr ⟨List.mem_toFinset.mp hFull,by simpa using hEq⟩),
        hOut⟩,he⟩)
  exact (Finset.card_le_card hS).trans (Finset.card_insert_le _ _)

set_option maxHeartbeats 12000000 in
theorem eventually_native_late_seed_disabled_paid_rows {a : ℝ} (ha : 0<a)
    (hThin : a≤2*(1/10000000000:ℝ)) (J : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ (all : Finset Offer) (g : Graph),NativeTerminalEndpoint n a all g →
      ∀ (T : Offer) (ban : Finset Offer),
      let full := seedDisabledCatalog all g T
      let sub := trimOffers full ban
      let hw := actual_open_link_trim_keeps_eligibility all g T ban
      (∀ e : CutEdge g,(incidence (full.toFinset\sub.toFinset) e.val).card≤J) →
      let C := physicalCatalog g sub.toFinset hw
      let q := nativeTerminalDepth n
      let D := lowerCommonD n
      (∀ e : HostEdge g,((C.offers e).card≤sharedUpperRows n)) ∧
      (∀ k∈({q,q+1}:Finset ℕ),∀ e p,p∈C.offers e→∀ s∈Icc (0:ℝ) 1,
        C.omit (C.depthHit k) e p s≤2*benchmark D s) ∧
      (∀ (B : ℕ),q≤B→∀ (e : HostEdge g) (s : ℝ),s∈Icc (0:ℝ) 1 →
        (callMass (rootCall (os:=sub) (L:=B) e {e}) (q+1) s).toReal≤2*benchmark D s) ∧
      (∀ (B : ℕ),q≤B→∀ (e f : HostEdge g),e≠f→∀ (p : Offer),
        p∉sub.toFinset→e.val∈faceEdges p→f.val∈faceEdges p→
        ∀ s∈Icc (0:ℝ) 1,callMass (rootCall (os:=sub) (L:=B) () {e,f}) q s≤
          (4:ℝ≥0∞)*weightENN D s) := by
  classical
  filter_upwards [eventually_native_late_physical_paid_rows ha hThin (J+1)] with n hCal
  intro all g hG T ban full sub hw hTrim C q D
  have hSub : sub=trimOffers (suffixCatalog all g) ({T}∪ban) := trimOffers_twice _ _ _
  have hBudget (e : CutEdge g) :
      (incidence ((suffixCatalog all g).toFinset\(trimOffers (suffixCatalog all g) ({T}∪ban)).toFinset) e.val).card≤J+1 := by
    rw [←hSub]
    exact (native_omitting_seed_adds_at_most_one_trim_per_row all g T ban e.val).trans
      (Nat.add_le_add_right (hTrim e) _)
  have h := hCal all g hG ({T}∪ban) hBudget
  let Good (U : {ls : List Offer // ∀ t∈ls.toFinset,Eligible g t}) : Prop :=
    let C := physicalCatalog g U.val.toFinset U.property
    (∀ e : HostEdge g,((C.offers e).card≤sharedUpperRows n)) ∧
    (∀ k∈({q,q+1}:Finset ℕ),∀ e p,p∈C.offers e→∀ s∈Icc (0:ℝ) 1,
      C.omit (C.depthHit k) e p s≤2*benchmark D s) ∧
    (∀ (B : ℕ),q≤B→∀ (e : HostEdge g) (s : ℝ),s∈Icc (0:ℝ) 1 →
      (callMass (rootCall (os:=U.val) (L:=B) e {e}) (q+1) s).toReal≤2*benchmark D s) ∧
    (∀ (B : ℕ),q≤B→∀ (e f : HostEdge g),e≠f→∀ (p : Offer),
      p∉U.val.toFinset→e.val∈faceEdges p→f.val∈faceEdges p→
      ∀ s∈Icc (0:ℝ) 1,callMass (rootCall (os:=U.val) (L:=B) () {e,f}) q s≤
        (4:ℝ≥0∞)*weightENN D s)
  have hEq : (⟨sub,hw⟩ : {ls : List Offer // ∀ t∈ls.toFinset,Eligible g t})=
      ⟨trimOffers (suffixCatalog all g) ({T}∪ban),trim_full_catalogue_eligible all g ({T}∪ban)⟩ :=
    Subtype.ext hSub
  have hs : Good ⟨trimOffers (suffixCatalog all g) ({T}∪ban),trim_full_catalogue_eligible all g ({T}∪ban)⟩ := h
  change Good ⟨sub,hw⟩
  exact (congrArg Good hEq).mpr hs

end
end JSP960.TrueFourCycle

