module

public import TrueFourCycleRestorePrivatePortTape
public import TrueFourCycleRestoreRimBanPrice
public import TrueFourCycleNativeCorePortCoarseTail
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set Finset
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 900000 in
/-- Restoration needs only the original two-sided common-cut singleton
    benchmark. No effective global row perturbation is used. The same
    finite trimmed catalogue is used for each distinct physical bank. -/
theorem eventually_restore_private_calibration :
    ∀ᶠ n : ℕ in atTop, ∀ (all : Finset Offer) (g : Graph),
      NativeTerminalEndpoint n nativeC4CutA all g →
      ∀ a b c d : Fin n,
      let os := suffixCatalog all g
      let ban := restoreRimBan a b c d os
      ∀ (B j : ℕ), nativeTerminalDepth n/2≤j+1 → j≤B →
      ∀ (e : HostEdge g) (s : ℝ), s∈Icc (0:ℝ) 1 →
        let q := benchmark (lowerCommonD n) s
        let u := offLifetimeTail (nativeEffectivePortLifeLaw (os:=os) (B:=B) ban j e) s
        |u-q| ≤ 3*(n:ℝ)^(-nativeC4CutA/4)*q := by
  have hJ : ∀ᶠ n : ℕ in atTop,(16:ℝ)≤(n:ℝ)^(nativeC4CutA/4) :=
    tendsto_natCast_atTop_atTop.eventually ((tendsto_rpow_atTop (by
      have ha := native_c4_cut_a_pos
      linarith : 0<nativeC4CutA/4)).eventually_ge_atTop (16:ℝ))
  filter_upwards [eventually_sharedIntegerCut_banned_singleton native_c4_cut_a_pos
    native_c4_cut_a_thin,eventually_native_half_depth_sees_full_private_rate,hJ] with n hCal hFuel hJ
  intro all g hG a b c d os ban B j hj hjB e s hs q u
  let sub := trimOffers os ban
  have hSub : sub.toFinset⊆os.toFinset := fun _ h =>
    List.mem_toFinset.mpr (List.mem_of_mem_filter (List.mem_toFinset.mp h))
  have hFE : ∀ U∈os.toFinset,Eligible g U :=
    fun U hU=>c4_suffix_catalog_eligible all g U (List.mem_toFinset.mp hU)
  have hSE : ∀ U∈sub.toFinset,Eligible g U := fun U hU=>hFE U (hSub hU)
  have hBan : os.toFinset\sub.toFinset⊆ban := by
    intro T hT
    obtain ⟨hO,hN⟩ := Finset.mem_sdiff.mp hT
    by_contra hn
    exact hN (List.mem_toFinset.mpr ((mem_trim_iff _ _ _).mpr ⟨List.mem_toFinset.mp hO,hn⟩))
  have hRm (e' : CutEdge g) : ((incidence (os.toFinset\sub.toFinset) e'.val).card:ℝ)≤16 := by
    have hR : (incidence (os.toFinset\sub.toFinset) e'.val).card≤ban.card :=
      (Finset.card_le_card (Finset.filter_subset_filter _ hBan)).trans
        (Finset.card_le_card (Finset.filter_subset _ _))
    exact_mod_cast hR.trans (restore_rim_ban_card a b c d os)
  have hD : lowerCommonD n=wheelCutDensity n (n.choose 2:ℝ) (actualCut (1/10000000000) n) := by
    rw [lowerCommonD_matches_wheelDensity,wheel_completeMass_choose]; rfl
  have hCan : ∀ f∈g.toFinset,f.1<f.2 := fun f hf=>hG.canonical f (List.mem_toFinset.mp hf)
  have hLive : ∀ f∈g.toFinset,
      |((edgeHitChoices os.toFinset f).card:ℝ)-
          wheelCutDensity n (n.choose 2:ℝ) (actualCut (1/10000000000) n)|≤
        (n:ℝ)^(-nativeC4CutA)*wheelCutDensity n (n.choose 2:ℝ) (actualCut (1/10000000000) n) := by
    intro f hf
    rw [←hD,show os.toFinset=liveProposals all g from by simp [os,suffixCatalog]]
    exact hG.live f hf
  have hW : wheelGuard n (actualCut (1/10000000000) n) (2^(33+1)-3) (n.choose 2:ℝ)
      ((n:ℝ)^(-nativeC4CutA/4)) (actualCut (1/10000000000) n) g := by
    rw [←wheel_completeMass_choose,←lowerCommonM₀_matches_completeMass]
    exact hG.wheels
  let c₀ := outsideSingleCall (os:=os) ban B e
  have hBig : 8*Real.exp 1*wheelCutDensity n (n.choose 2:ℝ) (actualCut (1/10000000000) n) ≤ (j+1:ℕ) := by
    rw [←hD]
    exact hFuel j hj
  have hC : j+1=0∨c₀.history.back.length+(j+1-1)≤B := Or.inr (by
    change 0+(j+1-1)≤B
    simpa using hjB)
  have hh := hCal g os sub hFE hSE hSub hG.full_pool hCan hG.bounded hLive hW e
    (16:ℝ) (by positivity) hJ hRm Unit B (j+1) hBig c₀ e rfl rfl hC s hs
  rw [←hD] at hh
  change |offLifetimeTail (nativeEffectivePortLifeLaw (os:=os) (B:=B) ban j e) s -
    benchmark (lowerCommonD n) s|≤_
  rw [effective_core_native_port_life_tail_exact ban j e (by linarith [hs.2])]
  change |(callMass c₀ (j+1) s).toReal-q|≤_
  apply abs_le.mpr
  constructor <;> linarith only [hh.1,hh.2]
end
end JSP960.TrueFourCycle
