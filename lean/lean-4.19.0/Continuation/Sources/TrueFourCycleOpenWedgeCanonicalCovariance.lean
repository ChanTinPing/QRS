module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeCanonicalOwnCell
public import TrueFourCycleOpenWedgePhysicalOwnerSum
public import TrueFourCycleOpenWedgeCanonicalDirty
public import TrueFourCycleOpenWedgeRosterReindex
@[expose] public section

/-! Exact fixed-prefix comparison of the genuine two-root covariance
to a finite anchored true owner sum. Dirty probabilities are taken in
the same real-roster tape type at that prefix. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.PrefixExpectation
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology Classical
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (n L v a c : ℕ) : Fintype (ValidAnchoredInitialLink n L v a c) := Fintype.ofFinite _

theorem valid_open_wedge_has_fixed_anchor {g : Graph} {T : Offer} {v a c : ℕ}
    {C : OpenWedgeChartCore} (h : C.valid T g v (edge v a) (edge a c)) :
    C.anchored v a c := by
  obtain ⟨hL,hV,_,_,_,hFirst,hFake⟩ := h
  have ha : a=C.path 0 := by
    rcases edge_eq_iff.mp hFirst with h|h
    · exact h.2
    · exact (hV 0 h.1).elim
  have hc : c=C.path (Fin.last C.len) := by
    rcases edge_eq_iff.mp hFake with h|h
    · exact h.2
    · have hs := C.path.injective (ha.symm.trans h.1)
      have hh := congrArg Fin.val hs
      change 0=C.len at hh
      omega
  exact ⟨ha.symm,hc.symm,hV⟩

def nativeOpenWedgeCovarianceAtPrefix (n : ℕ) (T : Offer)
    (v a c : ℕ) (t : Fin 3→ℝ) (h : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  let g := physicalCompleteGraph n
  let G := host g h
  let os := seedDisabledCatalog (physicalCompleteOffers n) G T
  let lab : Fin (Fintype.card (OfferType os))≃OfferType os := (Fintype.equivFin _).symm
  if traceGood (nativeC4Strong n) 0 g h ∧ edge a c∉G.toFinset ∧ Eligible (edge a c::G) T then
    rootCov clockMeasure (physicalRootFunction lab G (edge v a) (t 0))
      (physicalRootFunction lab G (edge v c) (t 1))
  else 0

def nativeOpenWedgeCutCostAtPrefix (n : ℕ) (T : Offer) (fake : Edge)
    (roots : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ) (h : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  let all := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let G := host g h
  let os := seedDisabledCatalog all G T
  let μ : Measure (OfferType os×Fin 2→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
  let raw := {x | ¬seedSixRaw os (nativeTerminalDepth n) x}
  if traceGood (nativeC4Strong n) 0 g h then
    (1/2:ℝ)*∑ p : OfferType os,
      ((μ (raw∪nativeOpenWedgeDirtyByName n all G T fake roots t p.val)).toReal+(μ raw).toReal)
  else 0

theorem native_open_wedge_cut_cost_nonneg (n : ℕ) (T : Offer) (fake : Edge)
    (roots : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ) (h : PrefixTrace (lowerCommonSteps n)) :
    0≤nativeOpenWedgeCutCostAtPrefix n T fake roots t h := by
  unfold nativeOpenWedgeCutCostAtPrefix
  dsimp only
  split <;> positivity

set_option maxHeartbeats 38000000 in
theorem eventually_open_wedge_actual_to_anchored_owner :
    ∀ᶠ n : ℕ in atTop,∀ (T : Offer) (v a c : ℕ)
      (_hvA : v≠a) (_hvC : v≠c) (_haC : a≠c) (_hT : faceVerts T={v,a,c})
      (_hBound : (edge a c).2<n)
      (roots : Fin 3→{e // e∈faceEdges T}) (_hRoots : Function.Injective roots)
      (_h0 : (roots 0).val=edge v a) (_h1 : (roots 1).val=edge v c) (_h2 : (roots 2).val=edge a c)
      (t : Fin 3→ℝ) (h : PrefixTrace (lowerCommonSteps n)),
      (∀ j,t j≤1) →
      |nativeOpenWedgeCovarianceAtPrefix n T v a c t h-
        (∑ L∈Finset.range (2*nativeTerminalDepth n+1),
          ∑ x : ValidAnchoredInitialLink n L v a c,nativeOpenWedgeCanonicalOwnCell n T v x.val.val roots t h)|≤
      nativeOpenWedgeCutCostAtPrefix n T (edge a c) roots t h := by
  classical
  filter_upwards [eventually_canonical_native_C4_handoff,
    eventually_native_seed_disabled_banned native_c4_cut_a_pos
      (by simpa only [sharedCutEta] using native_c4_cut_a_thin) (2+2*(17*40)),
    native_terminal_integer_bounds] with n hPhys hUpper hD
  intro T v a c hvA hvC haC hT hBound roots hRoots h0 h1 h2 t h ht
  let all := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let G := host g h
  let fake := edge a c
  let V := fake::G
  let q := nativeTerminalDepth n
  let os := seedDisabledCatalog all G T
  let phys : OfferType os≃Fin (Fintype.card (OfferType os)) := Fintype.equivFin _
  let good := traceGood (nativeC4Strong n) 0 g h
  have hPath {L : ℕ} (x : ValidAnchoredInitialLink n L v a c) :
      conePathClosure x.val.val=fake := by
    simp only [conePathClosure,x.val.property.1,x.val.property.2.1,fake]
  let own (L : ℕ) (xs : Fin (L+1)↪ℕ) (F : Edge) :=
    let init (U : Offer) (hU : U∈os) :=
      eligible_fake_cons_of_real G F U (seed_disabled_catalog_eligible all G T U hU)
    if good ∧ F∉G.toFinset then
      if el : Eligible (F::G) T then
        (1/2:ℝ)*∑ p : OfferType os,∫ x,
          nativeOpenWedgeCellRawScore init T v (roots 0).val F ⟨L,xs⟩ phys p q
            (fun i=>openWedgeSeedRoot (2*q) el (roots i)) t x
          ∂(PriorityClockLaw.clockMeasure clockMeasure)
      else 0
    else 0
  have hc : fake.1<fake.2 := by
    unfold fake edge
    rcases lt_or_gt_of_ne haC with h|h
    · simpa only [min_eq_left h.le,max_eq_right h.le] using h
    · simpa only [min_eq_right h.le,max_eq_left h.le] using h
  by_cases hGood : good ∧ fake∉G.toFinset ∧ Eligible V T
  · obtain ⟨hOk,hNo,hElig⟩ := id hGood
    have hEnd : nativeC4Strong n (lowerCommonSteps n) G := by
      simpa only [zero_add] using native_c4_trace_endpoint (nativeC4Strong n) h hOk
    have hG := (hPhys _ hEnd.1.1.1 hEnd.1.2 (native_c4_wheels_restrict hEnd.1.1.2)).1
    let hi (U : Offer) (hU : U∈os) :=
      eligible_fake_cons_of_real G fake U (seed_disabled_catalog_eligible all G T U hU)
    let e (j : Fin 3) := openWedgeSeedEdge hElig (roots j)
    let r (j : Fin 3) : Call Unit V os (2*q) := openWedgeSeedRoot (2*q) hElig (roots j)
    let dirty (p : OfferType os) := nativeFin2Tape ⁻¹'
      nativeOpenWedgeDirtyByName n all G T fake roots t p.val
    have hCan (f : Edge) (hf : f∈V.toFinset) : f.1<f.2 := by
      rw [show V=fake::G from rfl,List.toFinset_cons,Finset.mem_insert] at hf
      rcases hf with rfl|hF
      · exact hc
      · exact hG.canonical f (List.mem_toFinset.mp hF)
    have hBnd (f : Edge) (hf : f∈V.toFinset) : f.2<n := by
      rw [show V=fake::G from rfl,List.toFinset_cons,Finset.mem_insert] at hf
      rcases hf with rfl|hF
      · exact hBound
      · exact hG.bounded f hF
    have hSeed : faceEdges T⊆within (faceVerts T) V.toFinset :=
      fun f hf=>Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (eligible_iff_edges.mp hElig _ (mem_faceEdges.mp hf)),
        face_edge_endpoints hf⟩
    have hCap := canonical_open_wedge_dirty_cover all T fake hG hc hBound hElig roots t
      (hUpper all G hG T)
    have hq : 0<q := hD.2.2.1
    have hTop := actual_open_wedge_covariance_to_capped_owner_sum T v a c hvA hvC haC hT hNo
      hG.nodup (seed_disabled_catalog_nodup all G T) hi (seed_disabled_catalog_eligible all G T)
      ∅ phys q n (by omega : 0<2*q) (by omega : q≤2*q) hCan hBnd
      (seed_disabled_open_wedge_pool_complete all G hG T fake (by rw [show fake=edge a c from rfl,←h2]; exact (roots 2).property))
      hSeed (seed_disabled_catalog_enabled all G T) roots (fun j hj=>fun hh=>hj ((hRoots hh).symm))
      e (fun _=>rfl) h0 h1 h2 t ht dirty hCap
    let ν : Measure (RealKeys os Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let f (C : OpenWedgeChartCore) := ∑ p : OfferType os,
      ∫ x,nativeOpenWedgeCellRawScore hi T v (edge v a) fake C phys p q r t x ∂ν
    have hZero (C : OpenWedgeChartCore) (_ : C∈nativeOpenWedgeOwnerRoster n q)
        (hNot : ¬C.anchored v a c) : f C=0 := by
      have hn : ¬C.valid T V v (edge v a) fake := fun h=>hNot (valid_open_wedge_has_fixed_anchor h)
      unfold V at hn
      simp only [f,nativeOpenWedgeCellRawScore,ite_eq_right hn,integral_zero,Finset.sum_const_zero]
    have hJoin (L : ℕ) (x : ValidAnchoredInitialLink n L v a c) :
        nativeOpenWedgeCanonicalOwnCell n T v x.val.val roots t h=(1/2:ℝ)*f ⟨L,x.val.val⟩ := by
      change own L x.val.val (conePathClosure x.val.val)=_
      rw [hPath x]
      unfold own
      dsimp only
      rw [ite_eq_left ⟨hOk,hNo⟩,dite_eq_left hElig,h0]
    rw [show nativeOpenWedgeCovarianceAtPrefix n T v a c t h=
        rootCov clockMeasure (physicalRootFunction phys.symm G (edge v a) (t 0))
          (physicalRootFunction phys.symm G (edge v c) (t 1)) by
        unfold nativeOpenWedgeCovarianceAtPrefix
        dsimp only
        rw [ite_eq_left hGood]]
    simp_rw [hJoin,←Finset.mul_sum]
    rw [←native_open_wedge_roster_anchored_sum n q v a c f hZero]
    refine hTop.trans_eq ?_
    unfold nativeOpenWedgeCutCostAtPrefix
    dsimp only
    rw [ite_eq_left hOk]
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    let μ : Measure (OfferType os×Fin 2→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let bad : Set (OfferType os×Fin 2→ℝ) := {x | ¬seedSixRaw os q x}
    let W := nativeOpenWedgeDirtyByName n all G T fake roots t p.val
    change (ν ((nativeFin2Tape ⁻¹' bad)∪(nativeFin2Tape ⁻¹' W))).toReal+
       (ν (nativeFin2Tape ⁻¹' bad)).toReal=(μ (bad∪W)).toReal+(μ bad).toReal
    rw [←Set.preimage_union,nativeFin2Tape_measure_preimage os,nativeFin2Tape_measure_preimage os]
  · have hZero (L : ℕ) (x : ValidAnchoredInitialLink n L v a c) :
        nativeOpenWedgeCanonicalOwnCell n T v x.val.val roots t h=0 := by
      change own L x.val.val (conePathClosure x.val.val)=0
      rw [hPath x]
      unfold own
      dsimp only
      split
      · rename_i hf
        rw [dite_eq_right (fun hT=>hGood ⟨hf.1,hf.2,hT⟩)]
      · rfl
    simp only [hZero,Finset.sum_const_zero,sub_zero]
    unfold nativeOpenWedgeCovarianceAtPrefix
    dsimp only
    rw [ite_eq_right hGood,abs_zero]
    exact native_open_wedge_cut_cost_nonneg n T fake roots t h

end
end JSP960.TrueFourCycle
