module

public import TrueFourCycleEffectiveSignedResourceProxyPathNativeLongRosterDiscard
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open scoped Classical BigOperators Topology
noncomputable section

set_option maxHeartbeats 8500000 in
/-- Exact equality between finite named words on the original vertex
roster and the same seen-in-host anchor type used in the physical
cost. A nonzero valid core necessarily has a real incident edge at
its anchor. -/
theorem effective_proxy_native_long_valid_roster_reindex
    (N k : ℕ) (g : Graph) (F : Finset Offer) (first : CutFace F→Edge)
    (hSort : ∀ e∈g.toFinset,e.1<e.2) (hBound : ∀ e∈g.toFinset,e.2<N)
    (f : CutFace F→ℕ→(Fin (k+3)↪ℕ)→ℝ) :
    let X := EffectiveProxyLongConeIndex N k g F
    let J := (univ : Finset X).filter (effectiveProxyLongConeValid first)
    (∑ x∈J,f x.1 x.2.1.val x.2.2.val) =
      ∑ T : CutFace F,∑ v∈range N,∑ xs∈nativeBoundedConeWords N (k+2),
        if (OwnedMarkedCore.cone v (k+2) xs).valid T.val g (first T) then f T v xs else 0 := by
  classical
  intro X J
  change (∑ x∈(univ : Finset X).filter (effectiveProxyLongConeValid first),
    f x.1 x.2.1.val x.2.2.val)=_
  rw [sum_filter]
  simp only [X,EffectiveProxyLongConeIndex,Fintype.sum_sigma,effectiveProxyLongConeValid]
  apply sum_congr rfl
  intro T _
  let W := nativeBoundedConeWords N (k+2)
  let Q v xs := if (OwnedMarkedCore.cone v (k+2) xs).valid T.val g (first T)
    then f T v xs else 0
  change (∑ u : GraphVertex g,∑ xs : ↑W,Q u.val xs.val)=_
  have hWord (u : GraphVertex g) : (∑ xs : ↑W,Q u.val xs.val)=∑ xs∈W,Q u.val xs := by
    change (∑ xs∈W.attach,Q u.val xs.val)=_
    exact sum_attach W (Q u.val)
  simp only [hWord]
  change (∑ u∈(graphEndpoints g).attach,∑ xs∈W,Q u.val xs)=_
  rw [sum_attach (graphEndpoints g) (fun v=>∑ xs∈W,Q v xs)]
  apply sum_subset
  · intro v hv
    exact mem_range.mpr (effective_physical_graph_vertex_bound N g ⟨v,hv⟩ hSort hBound)
  · intro v _ hv
    apply sum_eq_zero
    intro xs _
    exact ite_eq_right (fun h=>hv (effective_proxy_native_valid_center_in_graph h))

/-- The actual score on the finite indexed long part of the literal
cone roster, with no external mask or graph labels introduced.
Its absolute whole-roster mass is o(N^-B) after a harmless power
margin. This is the exact removal that precedes relative port
replacement. -/
theorem effective_proxy_native_long_literals_discard (B : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ (K : Finset ℕ) (h : PrefixTrace (lowerCommonSteps n)),
      let g := host (physicalCompleteGraph n) h
      traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h →
      (∀ k∈K,4*(k+2)≤nativeTerminalDepth n ∧ effectiveProxyNativeLongRosterStart n≤(k+2)/2) →
      ∀ (F : Finset Offer), (∀ T∈F,Eligible g T) →
      ∀ (roots : (T : CutFace F)→Fin 3→{e // e∈faceEdges T.val})
        (t : CutFace F→Fin 3→ℝ), (∀ T j,t T j∈Icc (0:ℝ) 1) →
      (∑ T : CutFace F,∑ k∈K,∑ v∈range n,∑ xs∈nativeBoundedConeWords n (k+2),
        |nativeConeCanonicalEffectiveCell n T.val v xs (roots T) (t T) h|)≤(n:ℝ)^(-B) := by
  filter_upwards [effective_proxy_native_long_roster_discard B,eventually_canonical_native_C4_handoff]
    with n hTail hHost
  intro K h g hGood hK F hF roots t ht
  have hEnd : nativeC4Strong n (lowerCommonSteps n) g := by
    simpa only [zero_add] using native_c4_trace_endpoint (nativeC4Strong n) h hGood
  have hG : NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) g :=
    (hHost _ hEnd.1.1.1 hEnd.1.2 (native_c4_wheels_restrict hEnd.1.1.2)).1
  have hSort : ∀ e∈g.toFinset,e.1<e.2 := fun e he=>hG.canonical e (List.mem_toFinset.mp he)
  have hValid (T : CutFace F) (k v : ℕ) (xs : Fin (k+3)↪ℕ) :
      |nativeConeCanonicalEffectiveCell n T.val v xs (roots T) (t T) h| =
        if (OwnedMarkedCore.cone v (k+2) xs).valid T.val g (roots T 0).val then
          |nativeConeCanonicalEffectiveCell n T.val v xs (roots T) (t T) h| else 0 := by
    by_cases hv : (OwnedMarkedCore.cone v (k+2) xs).valid T.val g (roots T 0).val
    · rw [ite_eq_left hv]
    · rw [ite_eq_right hv]
      unfold nativeConeCanonicalEffectiveCell
      dsimp only
      rw [ite_eq_right (fun hy=>hv hy.2.2),abs_zero]
  rw [sum_comm]
  refine le_trans (le_of_eq ?_) (hTail K h hGood hK F hF roots t ht)
  apply sum_congr rfl
  intro k _
  rw [effective_proxy_native_long_valid_roster_reindex n k g F
    (fun T=>(roots T 0).val) hSort hG.bounded
    (fun T v xs=>|nativeConeCanonicalEffectiveCell n T.val v xs (roots T) (t T) h|)]
  apply sum_congr rfl
  intro T _
  apply sum_congr rfl
  intro v _
  exact sum_congr rfl (fun xs _=>hValid T k v xs)

#print axioms effective_proxy_native_long_literals_discard
end
end JSP960.TrueFourCycle
