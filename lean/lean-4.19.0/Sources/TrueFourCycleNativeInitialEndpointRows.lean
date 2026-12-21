module

public import TrueFourCycleNativeIntegerOmittedRows
public import TrueFourCycleNativeInitialBannedRows
public import TrueFourCycleNativeTerminalPhysicalEndpoint
public import TrueFourCycleSeedDisabledCalibration
@[expose] public section

/-! For the actual prefix graph, banning all named open-link faces
after banning the anchored seed triangle removes at most three
candidates on each physical resource. Thus the two distinct row
estimates needed by the signed initial bound hold on this one
catalogue and on both adjacent depth levels. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity Filter Set
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.PreparedCalibration
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem actual_open_link_trim_keeps_eligibility (all : Finset Offer) (g : Graph)
    (T : Offer) (ban : Finset Offer) :
    ∀ U∈(trimOffers (seedDisabledCatalog all g T) ban).toFinset,Eligible g U :=
  fun U hU=>seed_disabled_catalog_eligible all g T U
    ((mem_trim_iff _ _ _).mp (List.mem_toFinset.mp hU)).1

set_option maxHeartbeats 4400000 in
theorem eventually_native_actual_open_link_rows {a : ℝ} (ha : 0<a)
    (hThin : a≤2*(1/10000000000:ℝ)) :
    ∀ᶠ n : ℕ in atTop,∀ (all : Finset Offer) (g : Graph),NativeTerminalEndpoint n a all g →
      ∀ (T : Offer) (L : ℕ) (v : ℕ) (vs : Fin (L+1)↪ℕ) (_hv : ∀ i,v≠vs i)
      (τ : Fin L→Offer) (_hτ : ∀ j,faceVerts (τ j)={v,vs j.castSucc,vs j.succ})
      (ban : Finset Offer)
      (_hBan : ∀ U∈seedDisabledCatalog all g T,U∈ban→∃ j,τ j=U),
      let sub := trimOffers (seedDisabledCatalog all g T) ban
      let hw := actual_open_link_trim_keeps_eligibility all g T ban
      let C := physicalCatalog g sub.toFinset hw
      let q := nativeTerminalDepth n
      let D := lowerCommonD n
      (∀ e : HostEdge g,((C.offers e).card≤sharedUpperRows n)) ∧
      (∀ k∈({q,q+1}:Finset ℕ),∀ e p,p∈C.offers e→∀ s∈Icc (0:ℝ) 1,
        C.omit (C.depthHit k) e p s≤2*benchmark D s) ∧
      (∀ (B : ℕ),q≤B→∀ (e : HostEdge g) (s : ℝ),s∈Icc (0:ℝ) 1 →
        (callMass (rootCall (os:=sub) (L:=B) e {e}) (q+1) s).toReal≤2*benchmark D s) := by
  have hJ : ∀ᶠ n : ℕ in atTop,(3:ℝ)≤(n:ℝ)^(a/4) :=
    tendsto_natCast_atTop_atTop.eventually ((tendsto_rpow_atTop (by linarith : 0<a/4)).eventually_ge_atTop 3)
  have hSmall : ∀ᶠ n : ℕ in atTop,(n:ℝ)^(-a/4)≤1/5 :=
    by simpa only [neg_div] using (tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_neg_atTop (by linarith : 0<a/4)).eventually_le_const (by norm_num : (0:ℝ)<1/5)))
  filter_upwards [eventually_sharedIntegerCut_banned_omitted_rows ha hThin,
    eventually_sharedIntegerCut_banned_singleton ha hThin,
    native_terminal_integer_bounds,hJ,hSmall,eventually_ge_atTop (1:ℕ)] with
    n hO hS hNumeric hJ hSmall hn
  intro all g hG T L v vs hv τ hτ ban hBan sub hw C q D
  let full := suffixCatalog all g
  have hFE : ∀ U∈full.toFinset,Eligible g U := fun U hU=>
    c4_suffix_catalog_eligible all g U (List.mem_toFinset.mp hU)
  have hSub : sub.toFinset⊆full.toFinset := by
    intro U hU
    exact List.mem_toFinset.mpr ((mem_trim_iff _ _ _).mp
      ((mem_trim_iff _ _ _).mp (List.mem_toFinset.mp hU)).1).1
  have hTrim : sub=trimOffers full ({T}∪ban) := trimOffers_twice full _ _
  have hRm (e : CutEdge g) : ((incidence (full.toFinset\sub.toFinset) e.val).card:ℝ)≤3 := by
    rw [hTrim]
    exact_mod_cast actual_open_link_banned_rows_remove_at_most_three v vs hv τ hτ T full ({T}∪ban)
      (fun U hU hMem=>by
        rcases Finset.mem_union.mp hMem with hit|hit
        · exact .inl (Finset.mem_singleton.mp hit)
        · by_cases hEq : U=T
          · exact .inl hEq
          · exact .inr (hBan _ ((mem_trim_iff _ _ _).mpr ⟨hU,by simpa using hEq⟩) hit)) e.val
  have hD : D=wheelCutDensity n (n.choose 2:ℝ) (actualCut (1/10000000000) n) :=
    by change lowerCommonD n = _; rw [lowerCommonD_matches_wheelDensity,wheel_completeMass_choose]; rfl
  have hCan : ∀ e∈g.toFinset,e.1<e.2 := fun e he=>hG.canonical e (List.mem_toFinset.mp he)
  have hLive : ∀ e∈g.toFinset,
      |((edgeHitChoices full.toFinset e).card:ℝ)-
          wheelCutDensity n (n.choose 2:ℝ) (actualCut (1/10000000000) n)|≤
        (n:ℝ)^(-a)*wheelCutDensity n (n.choose 2:ℝ) (actualCut (1/10000000000) n) := by
    intro e he
    rw [←hD,show full.toFinset=liveProposals all g from by simp [full,suffixCatalog]]
    exact hG.live e he
  have hW : wheelGuard n (actualCut (1/10000000000) n) (2^(33+1)-3) (n.choose 2:ℝ)
      ((n:ℝ)^(-a/4)) (actualCut (1/10000000000) n) g := by
    rw [←wheel_completeMass_choose,←lowerCommonM₀_matches_completeMass]
    exact hG.wheels
  obtain ⟨hD₁,_,_,_,_,hDepth,_,_,_,_⟩ := hNumeric
  refine ⟨?_,?_,?_⟩
  · intro e
    let S := C.offers e
    have hFin : S.image Subtype.val⊆incidence full.toFinset e.val := by
      intro U hU
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hU
      exact Finset.mem_filter.mpr ⟨hSub p.property,
        ((mem_physicalCatalog g sub.toFinset hw p e).mp hp)⟩
    rw [←Finset.card_image_of_injective S Subtype.val_injective]
    exact (Finset.card_le_card hFin).trans (hG.rows ha.le hn e.val)
  · intro k hk e p hp s hs
    have hqk : q≤k := by
      rcases Finset.mem_insert.mp hk with (rfl|h)
      · exact le_rfl
      · rw [Finset.mem_singleton.mp h]
        omega
    have hk' : 8*Real.exp 1*D≤(k:ℝ) :=
      hDepth.trans (by exact_mod_cast hqk)
    have hh := hO g full sub hFE hw hSub hG.full_pool hCan hG.bounded hLive hW e 3
      (by norm_num) hJ hRm k (by rwa [←hD]) e p hp s hs
    rw [←hD] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith only [hSmall])
      (benchmark_pos (by linarith) hs.1).le)
  · intro B hB e s hs
    have hk' : 8*Real.exp 1*D≤(q+1:ℕ) :=
      hDepth.trans (by exact_mod_cast Nat.le_succ q)
    let c := rootCall (os:=sub) (L:=B) e {e}
    have hC : q+1=0∨c.history.back.length+(q+1-1)≤B := Or.inr (by
      change 0+(q+1-1)≤B
      simpa using hB)
    have hh := (hS g full sub hFE hw hSub hG.full_pool hCan hG.bounded hLive hW e 3 (by norm_num)
      hJ hRm (HostEdge g) B (q+1) (by rwa [←hD]) c e rfl rfl hC s hs).2
    rw [←hD] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith only [hSmall])
      (benchmark_pos (by linarith) hs.1).le)

end
end JSP960.TrueFourCycle
