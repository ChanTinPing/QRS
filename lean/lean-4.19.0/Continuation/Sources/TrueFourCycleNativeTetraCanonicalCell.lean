module

public import TrueFourCycleNativeTetraCanonicalRoles
@[expose] public section

/-! Local same-cut transfer for an actual tetra owner. The three
named marks and the six distinct measured deaths are packed
together; the passive base edge is not made independent of the
effective two-root readout. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

theorem native_tetra_seed_disabled_omits (all : Finset Offer) (G : Graph) (T : Offer) :
    T∉seedDisabledCatalog all G T := by
  intro h
  exact ((mem_trim_iff _ _ _).mp h).2 (Finset.mem_singleton_self _)

theorem native_trimmed_physical_rows_le {n : ℕ} {a : ℝ} {G : Graph} {all : Finset Offer}
    (hG : NativeTerminalEndpoint n a all G) (ha : 0≤a) (hn : 1≤n)
    (T : Offer) (ban : Finset Offer)
    (hw : ∀ U∈(trimOffers (seedDisabledCatalog all G T) ban).toFinset,Eligible G U) :
    ∀ e,((physicalCatalog G (trimOffers (seedDisabledCatalog all G T) ban).toFinset hw).offers e).card≤
      sharedUpperRows n := by
  classical
  intro e
  rw [physical_offer_count_eq_edgeHits]
  apply le_trans _ (hG.rows ha hn e.val)
  apply Finset.card_le_card
  intro U hU
  rcases Finset.mem_filter.mp hU with ⟨hu,he⟩
  refine Finset.mem_filter.mpr ⟨?_,mem_faceEdges.mpr he⟩
  have hu' := ((mem_trim_iff _ _ _).mp (List.mem_toFinset.mp hu)).1
  exact List.mem_toFinset.mpr (((mem_trim_iff _ _ _).mp hu').1)

def nativeTetraCanonicalRawCost (q row : ℕ) : ℝ :=
  24*((3*(row:ℝ))^(q/2)/((q/2).factorial:ℝ))

theorem native_tetra_canonical_raw_nonneg (q row : ℕ) :
    0≤nativeTetraCanonicalRawCost q row := by unfold nativeTetraCanonicalRawCost; positivity

def nativeTetraCanonicalOwnCell (n : ℕ) (T : Offer)
    (z : ℕ) (roots : Fin 3→{e // e∈faceEdges T})
    (t : Fin 3→ℝ) (h : PrefixTrace (lowerCommonSteps n)) : ℝ := by
  let g := physicalCompleteGraph n
  let G := host g h
  let all := physicalCompleteOffers n
  let os := seedDisabledCatalog all G T
  let q := nativeTerminalDepth n
  let phys : OfferType os≃Fin (Fintype.card (OfferType os)) := Fintype.equivFin _
  exact if traceGood (nativeC4Strong n) 0 g h then
    if hT : Eligible G T then (1/2:ℝ)*∑ p : OfferType os,∫ x,
      nativeOwnedCellRawScore (seed_disabled_catalog_eligible all G T)
        T (roots 0).val (.tetra z) phys p q
        (fun i=>nativeSeedScanRoot all (2*q) hT (roots i)) t x
      ∂(PriorityClockLaw.clockMeasure clockMeasure)
    else 0
  else 0

def nativeTetraCanonicalEffectiveCell (n : ℕ) (T : Offer)
    (z : ℕ) (roots : Fin 3→{e // e∈faceEdges T}) (hRoots : Function.Injective roots)
    (t : Fin 3→ℝ) (h : PrefixTrace (lowerCommonSteps n)) : ℝ := by
  let g := physicalCompleteGraph n
  let G := host g h
  let all := physicalCompleteOffers n
  let os := seedDisabledCatalog all G T
  let q := nativeTerminalDepth n
  let S := insert z (faceVerts T)
  let seed := tetraNamedSeed S
  let ban := tetraNamedBan seed os
  let d := q/2-1
  exact if traceGood (nativeC4Strong n) 0 g h ∧ Eligible G T then
    if hY : NativeTerminalEndpoint n nativeC4CutA all G ∧
      (OwnedMarkedCore.tetra z).valid T G (roots 0).val then
      let hLive : seed⊆G.toFinset := fun e he=> (Finset.mem_filter.mp
        (show e∈within S G.toFinset by rw [hY.2.2]; exact he)).1
      let R := make_native_disabled_tetra_roles hY.1 T z hY.2.1 hLive
      let D : Measure TetraGreedyTape := (Measure.pi (fun _ : Fin 3=>clockMeasure)).prod
        (Measure.pi fun e : TetraPortKey=>nativeEffectivePortLifeLaw (os:=os) (B:=2*q) ban d (R.ports e))
      tetraPackedActivePassive D (nativeTetraOriginalRootPerm roots hRoots) t
    else 0
  else 0

theorem native_tetra_full_exterior_nonneg (n : ℕ) (T : Offer) (V : TetraNativeV n)
    (r : Fin 3→↑(tetraNamedSeed V.val)) (t : Fin 3→ℝ)
    (h : PrefixTrace (lowerCommonSteps n)) :
    0≤nativeTetraDisabledFullExteriorAtPrefix n T V r t h := by
  unfold nativeTetraDisabledFullExteriorAtPrefix
  dsimp only
  split
  · exact Finset.sum_nonneg (fun _ _=>ENNReal.toReal_nonneg)
  · exact le_rfl

set_option maxHeartbeats 37000000 in
theorem eventually_actual_native_canonical_tetra_cell :
    ∀ᶠ n : ℕ in atTop,∀ (T : Offer) (z : Fin n) (hz : z.val∉faceVerts T)
      (hTB : ∀ a∈faceVerts T,a<n) (roots : Fin 3→{e // e∈faceEdges T})
      (hRoots : Function.Injective roots) (t : Fin 3→ℝ) (h : PrefixTrace (lowerCommonSteps n)),
      (∀ i,t i≤1) →
      |nativeTetraCanonicalOwnCell n T z.val roots t h-
          nativeTetraCanonicalEffectiveCell n T z.val roots hRoots t h|≤
        (1/2:ℝ)*nativeTetraDisabledFullExteriorAtPrefix n T
          (nativeTetraCanonicalVertices T z hz hTB)
          (nativeTetraCanonicalEdgeRoots T z hz hTB roots) t h+
        nativeTetraCanonicalRawCost (nativeTerminalDepth n) (sharedUpperRows n) := by
  classical
  have hQ := tendsto_natCast_atTop_atTop.eventually
    ((tendsto_rpow_atTop (show 0<nativeTerminalTheta by norm_num [nativeTerminalTheta])).eventually_ge_atTop 8)
  filter_upwards [eventually_canonical_native_C4_handoff,hQ,eventually_ge_atTop (1:ℕ)] with n hH hQ hn
  intro T z hz hTB roots hRoots t h ht
  let g := physicalCompleteGraph n
  let G := host g h
  let all := physicalCompleteOffers n
  let os := seedDisabledCatalog all G T
  let q := nativeTerminalDepth n
  let S := insert z.val (faceVerts T)
  let seed := tetraNamedSeed S
  let ban := tetraNamedBan seed os
  let d := q/2-1
  let j := nativeTetraOriginalRootPerm roots hRoots
  have hq : 8≤q := by exact_mod_cast hQ.trans (Nat.le_ceil _)
  have hd : d+1=q/2 := by dsimp [d]; omega
  have hN := native_tetra_full_exterior_nonneg n T (nativeTetraCanonicalVertices T z hz hTB)
    (nativeTetraCanonicalEdgeRoots T z hz hTB roots) t h
  have hP := native_tetra_canonical_raw_nonneg q (sharedUpperRows n)
  have hRHS : 0≤(1/2:ℝ)*nativeTetraDisabledFullExteriorAtPrefix n T
      (nativeTetraCanonicalVertices T z hz hTB) (nativeTetraCanonicalEdgeRoots T z hz hTB roots) t h+
        nativeTetraCanonicalRawCost q (sharedUpperRows n) := by positivity
  by_cases hGood : traceGood (nativeC4Strong n) 0 g h
  · by_cases hT : Eligible G T
    · by_cases hV : (OwnedMarkedCore.tetra z.val).valid T G (roots 0).val
      · have hEnd : nativeC4Strong n (lowerCommonSteps n) G := by
          simpa only [zero_add] using native_c4_trace_endpoint (nativeC4Strong n) h hGood
        have hG : NativeTerminalEndpoint n nativeC4CutA all G :=
          (hH _ hEnd.1.1.1 hEnd.1.2 (native_c4_wheels_restrict hEnd.1.1.2)).1
        have hLive : seed⊆G.toFinset := by
          intro e he
          have he' : e∈within S G.toFinset := hV.2.symm ▸ he
          exact (Finset.mem_filter.mp he').1
        let R := make_native_disabled_tetra_roles hG T z.val hz hLive
        let init := seed_disabled_catalog_eligible all G T
        let phys : OfferType os≃Fin (Fintype.card (OfferType os)) := Fintype.equivFin _
        let ord : EffectiveScopedBase G os (2*q) ban≃Fin
          (Fintype.card (EffectiveScopedBase G os (2*q) ban)) := Fintype.equivFin _
        have hR (i : Fin 3) : (R.ports (.inl (j i))).val=(roots i).val :=
          native_disabled_tetra_role_base_exact hG T z.val hz hLive roots hRoots i
        have hStart : (fun i=>rootCall (os:=os) (L:=2*q) () {R.ports (.inl (j i))})=
            fun i=>nativeSeedScanRoot all (2*q) hT (roots i) := by
          funext i
          unfold nativeSeedScanRoot nativeTerminalRoot
          exact congrArg (rootCall (os:=os) (L:=2*q) ())
            (congrArg (fun e : HostEdge G => ({e} : Finset (HostEdge G))) (Subtype.ext (hR i)))
        have hLocal := actual_original_tetra_owned_cell_to_packed_effective T
          (native_tetra_seed_disabled_omits all G T) z.val hz init
          (fun e he=>hG.canonical e (List.mem_toFinset.mp he)) hV.2 R j (fun _=>())
          (fun i=>by rw [hR i]; exact (roots i).property) t ht d q (by dsimp [d]; omega)
            (by omega) (by omega) phys ord
        have hExtRoot :
            (fun i=>rootCall (os:=os) (L:=2*q) () {R.ports (.inl (j i))})=
            fun i=>nativeTerminalRoot (g:=G) (os:=os) (2*q)
              ⟨(roots i).val,hLive ((nativeTetraCanonicalEdgeRoots T z hz hTB roots i).property)⟩ := by
          funext i
          unfold nativeTerminalRoot
          exact congrArg (rootCall (os:=os) (L:=2*q) ())
            (congrArg (fun e : HostEdge G => ({e} : Finset (HostEdge G))) (Subtype.ext (hR i)))
        let hw (U : Offer) (hU : U∈(trimOffers os ban).toFinset) :=
          init U ((mem_trim_iff _ _ _).mp (List.mem_toFinset.mp hU)).1
        have hRaw := native_tetra_private_depth_bad_le (B:=2*q) R (d+1) (sharedUpperRows n) hw
          (native_trimmed_physical_rows_le hG native_c4_cut_a_pos.le hn T ban hw)
        rw [hd] at hRaw
        have hFinite : (((6*(3*sharedUpperRows n)^(q/2) : ℕ):ℝ≥0∞)*
            ((q/2).factorial:ℝ≥0∞)⁻¹)≠⊤ :=
          ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.mpr (by positivity))
        have hReal := ENNReal.toReal_mono hFinite hRaw
        dsimp only at hLocal
        rw [hd,hR 0,hStart] at hLocal
        have hBound := mul_le_mul_of_nonneg_left hReal (show (0:ℝ)≤4 by norm_num)
        have hRawCost :
            4*((PriorityClockLaw.clockMeasure clockMeasure)
                (nativeTetraEffectiveDepthBad (B:=2*q) R (q/2))).toReal≤
              nativeTetraCanonicalRawCost q (sharedUpperRows n) := by
          refine hBound.trans_eq ?_
          rw [ENNReal.toReal_mul,ENNReal.toReal_inv]
          simp only [ENNReal.toReal_natCast]
          push_cast
          unfold nativeTetraCanonicalRawCost
          ring
        unfold nativeTetraCanonicalOwnCell nativeTetraCanonicalEffectiveCell
          nativeTetraDisabledFullExteriorAtPrefix
        dsimp only
        rw [ite_eq_left hGood,dite_eq_left hT,ite_eq_left ⟨hGood,hT⟩,dite_eq_left ⟨hG,hV⟩,
          dite_eq_left ⟨hGood,hLive⟩]
        have hR' : (fun i=>nativeSeedScanRoot all (2*q) hT (roots i))=
            fun i=>nativeTerminalRoot (g:=G) (os:=os) (2*q)
              ⟨(roots i).val,hLive ((nativeTetraCanonicalEdgeRoots T z hz hTB roots i).property)⟩ :=
          hStart.symm.trans hExtRoot
        rw [hR'] at hLocal
        exact hLocal.trans (add_le_add_right hRawCost _)
      · have hBad : ¬ (NativeTerminalEndpoint n nativeC4CutA all G ∧
            (OwnedMarkedCore.tetra z.val).valid T G (roots 0).val) := fun hh=>hV hh.2
        simpa [nativeTetraCanonicalOwnCell,nativeTetraCanonicalEffectiveCell,g,G,all,hGood,hT,
          hBad,nativeOwnedCellRawScore,hV] using hRHS
    · simpa [nativeTetraCanonicalOwnCell,nativeTetraCanonicalEffectiveCell,g,G,hT] using hRHS
  · simpa [nativeTetraCanonicalOwnCell,nativeTetraCanonicalEffectiveCell,g,hGood] using hRHS

end
end JSP960.TrueFourCycle
