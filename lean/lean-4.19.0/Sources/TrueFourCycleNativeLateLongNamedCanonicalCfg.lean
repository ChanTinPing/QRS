module

public import TrueFourCycleNativeLateLongNamedEffectiveCanonical
public import TrueFourCycleNativeLateLongExteriorCanonicalCfg
@[expose] public section

/-! In the literal canonical named experiment the inert private
address can be chosen from the actual trimmed row at the passive
closure edge. It has no role in any selected or exposed clock. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture Filter
open scoped Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

set_option maxHeartbeats 14500000 in
theorem actual_open_cone_named_dummy_exists
    {n L v : ℕ} {G : Graph} {T : Offer} (vs : Fin (L+1)↪ℕ)
    (hv : ∀ i,v≠vs i) (hL : 2≤L)
    (hG : NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) G)
    (hδ : (n:ℝ)^(-nativeC4CutA)≤1/2) (hD : 4≤lowerCommonD n) :
    let all := physicalCompleteOffers n
    let os := seedDisabledCatalog all G T
    let seed := conePathCore v vs
    let ban := nativeLongConeBan os seed
    ∀ _y : LongAnchoredPrefixHost Unit G os (2*nativeTerminalDepth n) (nativeTerminalDepth n)
      n (sharedUpperRows n) L v vs seed (conePathVertices v vs) ban (lowerCommonD n),
      Nonempty (Address Unit G (trimOffers os ban) (2*nativeTerminalDepth n)) := by
  classical
  intro all os seed ban y
  let e := y.e₂
  let pool := edgeHitChoices (liveProposals all G) e.val
  have hRow := (abs_le.mp (hG.live e.val e.property)).1
  have hCard : 1<pool.card := by
    have hBound : (1/2:ℝ)*lowerCommonD n≤pool.card := by
      have h := mul_le_mul_of_nonneg_right hδ (by linarith : 0≤lowerCommonD n)
      change -((n:ℝ)^(-nativeC4CutA)*lowerCommonD n)≤(pool.card:ℝ)-lowerCommonD n at hRow
      linarith
    exact_mod_cast (show (1:ℝ)<pool.card by linarith)
  obtain ⟨U,hUP,hUT⟩ := (Finset.one_lt_card_iff_nontrivial.mp hCard).exists_ne T
  obtain ⟨hLive,hEdge⟩ : U∈liveProposals all G ∧ e.val∈U.edges := Finset.mem_filter.mp hUP
  have hU : U∈os := (mem_trim_iff _ _ _).mpr ⟨by simpa only [suffixCatalog,Finset.mem_toList] using hLive,
    by simpa only [Finset.mem_singleton] using hUT⟩
  have hNot : U∉ban := by
    intro h
    obtain ⟨j,hj⟩ := y.namesExhaust U hU ((y.hBan U hU).mp h)
    have hx : conePathClosure vs∈faceEdges (y.tau j).val := by
      rw [hj,←y.h2]
      exact mem_faceEdges.mpr hEdge
    rw [coneFace_exact_edges v vs hv (y.tau j).val j (y.tauVerts j)] at hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with he|he|he
    · exact conePathClosure_not_spoke v vs hv (Finset.mem_image.mpr ⟨j.castSucc,Finset.mem_univ _,he.symm⟩)
    · exact conePathClosure_not_spoke v vs hv (Finset.mem_image.mpr ⟨j.succ,Finset.mem_univ _,he.symm⟩)
    · exact conePathClosure_not_rim vs hL (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,he.symm⟩)
  let Q : OfferType (trimOffers os ban) := ⟨U,List.mem_toFinset.mpr ((mem_trim_iff _ _ _).mpr ⟨hU,hNot⟩)⟩
  exact ⟨(rootCall () {e},Q)⟩

def canonicalNativeLongNamedCfg (n : ℕ) (T : Offer) (L v : ℕ) (vs : Fin (L+1)↪ℕ)
    (t : Fin 3→ℝ) : LongNamedActualCfg n T L v vs := by
  classical
  intro h
  match canonicalNativeLongOrdinaryCfg n T L v vs t h with
  | none => exact none
  | some y =>
    exact if hA : Nonempty (Address Unit _ _ (2*nativeTerminalDepth n)) then
      some (y,Classical.choice hA)
    else none

set_option maxHeartbeats 15500000 in
theorem eventually_canonical_native_long_named_cfg_is_actual :
    ∀ᶠ n : ℕ in atTop,∀ (T : Offer) (L v : ℕ) (vs : Fin (L+1)↪ℕ) (t : Fin 3→ℝ)
      (h : PrefixTrace (lowerCommonSteps n)),
      let g := host (physicalCompleteGraph n) h
      3≤L → (∀ i,v≠vs i) →
      NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) g →
      faceEdges T=conePathSeed v vs → within (conePathVertices v vs) g.toFinset=conePathCore v vs →
      ∃ X,canonicalNativeLongNamedCfg n T L v vs t h=some X ∧ X.1.t=t := by
  classical
  have hδ := (tendsto_rpow_neg_atTop native_c4_cut_a_pos).comp tendsto_natCast_atTop_atTop
  have hδEv := hδ.eventually_le_const (by norm_num : (0:ℝ)<1/2)
  have hD := tendsto_natCast_atTop_atTop.eventually
    ((tendsto_rpow_atTop (show 0<2*sharedCutEta by norm_num [sharedCutEta])).eventually_ge_atTop 4)
  filter_upwards [eventually_canonical_native_long_ordinary_cfg_is_actual,hδEv,hD,eventually_ge_atTop (12:ℕ)]
    with n hC hδN hD hn
  intro T L v vs t h g hL hv hG hT hAll
  obtain ⟨X,hX,hXt⟩ := hC T L v vs t h hL hv hG hT hAll
  have hD' : 4≤lowerCommonD n := hD.trans
    (integer_cut_polynomial_corridor sharedCutEta_lower_admissible.1.le (by norm_num [sharedCutEta]) hn).2.2.1
  have hN := actual_open_cone_named_dummy_exists (T:=T) vs hv (by omega) hG hδN hD' X
  unfold canonicalNativeLongNamedCfg
  rw [hX]
  dsimp only
  rw [dite_eq_left hN]
  exact ⟨(X,Classical.choice hN),rfl,hXt⟩

end
end JSP960.TrueFourCycle
