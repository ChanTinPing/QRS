module

public import TrueFourCycleNativeIntegerOmittedRows
public import TrueFourCycleNativeInitialEndpointRows
public import TrueFourCycleNativeLateFixedOldRows
@[expose] public section

/-! All actual old and deep fresh charged row estimates on the
shared integer prefix. Any finite uniform row-loss cap J is allowed;
in particular the enlarged old chart and the initial declared core
can use different trims on the same graph. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity Filter Set
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookSingleSurvival.OffPathTiming JSP960.BookSingleSurvival.OffPathEnvelope MeasureTheory
open scoped ENNReal Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem trim_full_catalogue_eligible (all : Finset Offer) (g : Graph) (ban : Finset Offer) :
    ∀ U∈(trimOffers (suffixCatalog all g) ban).toFinset,Eligible g U :=
  fun U hU=>c4_suffix_catalog_eligible all g U
    ((mem_trim_iff _ _ _).mp (List.mem_toFinset.mp hU)).1

set_option maxHeartbeats 4400000 in
theorem eventually_native_late_physical_paid_rows {a : ℝ} (ha : 0<a)
    (hThin : a≤2*(1/10000000000:ℝ)) (J : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ (all : Finset Offer) (g : Graph),NativeTerminalEndpoint n a all g →
      ∀ ban : Finset Offer,
      let full := suffixCatalog all g
      let sub := trimOffers full ban
      let hw := trim_full_catalogue_eligible all g ban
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
  have hJ : ∀ᶠ n : ℕ in atTop,(J:ℝ)≤(n:ℝ)^(a/4) :=
    tendsto_natCast_atTop_atTop.eventually ((tendsto_rpow_atTop (by linarith : 0<a/4)).eventually_ge_atTop (J:ℝ))
  have hSmall : ∀ᶠ n : ℕ in atTop,(n:ℝ)^(-a/4)≤1/5 :=
    by simpa only [neg_div] using (tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_neg_atTop (by linarith : 0<a/4)).eventually_le_const (by norm_num : (0:ℝ)<1/5)))
  filter_upwards [eventually_sharedIntegerCut_banned_omitted_rows ha hThin,
    eventually_sharedIntegerCut_banned_singleton ha hThin,eventually_sharedIntegerCut_banned_pair ha hThin,
    native_terminal_integer_bounds,hJ,hSmall,eventually_ge_atTop (1:ℕ)] with
    n hO hS hPair hNumeric hJ hSmall hn
  intro all g hG ban full sub hw hRemoved C q D
  have hFE : ∀ U∈full.toFinset,Eligible g U := fun U hU=>
    c4_suffix_catalog_eligible all g U (List.mem_toFinset.mp hU)
  have hSub : sub.toFinset⊆full.toFinset := fun U hU =>
    List.mem_toFinset.mpr ((mem_trim_iff _ _ _).mp (List.mem_toFinset.mp hU)).1
  have hRm (e : CutEdge g) : ((incidence (full.toFinset\sub.toFinset) e.val).card:ℝ)≤J := by
    exact_mod_cast hRemoved e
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
  refine ⟨?_,?_,?_,?_⟩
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
    have hh := hO g full sub hFE hw hSub hG.full_pool hCan hG.bounded hLive hW e J
      (Nat.cast_nonneg _) hJ hRm k (by rwa [←hD]) e p hp s hs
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
    have hh := (hS g full sub hFE hw hSub hG.full_pool hCan hG.bounded hLive hW e J (Nat.cast_nonneg _)
      hJ hRm (HostEdge g) B (q+1) (by rwa [←hD]) c e rfl rfl hC s hs).2
    rw [←hD] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith only [hSmall])
      (benchmark_pos (by linarith) hs.1).le)
  · intro B hB e f hEF parent hOff he hf t ht
    let c := rootCall (os:=sub) (L:=B) () {e,f}
    have hCap : q=0∨c.history.back.length+(q-1)≤B := Or.inr (by
      change 0+(q-1)≤B
      omega)
    have hP := (hPair g full sub hFE hw hSub hG.full_pool hCan hG.bounded hLive hW e J
      (Nat.cast_nonneg _) hJ hRm Unit B q (by rwa [←hD]) c e f hEF rfl rfl hCap
      parent hOff he hf t ht).2
    rw [←hD] at hP
    have hW₀ : 0≤weight D t := by
      have hPosD : 0≤D := by change 0≤lowerCommonD n; linarith
      have hPosT : 0≤t := ht.1
      unfold weight
      positivity
    have hδ : 0≤(n:ℝ)^(-a/4) := by positivity
    have hP' : (callMass c q t).toReal≤4*weight D t :=
      hP.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hSmall,hδ,
        show 0 ≤ ((n:ℝ)^(-a/4))*(1/5-(n:ℝ)^(-a/4)) from mul_nonneg hδ (sub_nonneg.mpr hSmall)]) hW₀)
    have hM : callMass c q t≠⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (by
      unfold callMass
      exact prob_le_one)
    change callMass c q t≤4*weightENN D t
    rw [show callMass c q t=ENNReal.ofReal (callMass c q t).toReal from
      (ENNReal.ofReal_toReal hM).symm,weightENN,←show ENNReal.ofReal 4=(4:ℝ≥0∞) by norm_num,
      ←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
    exact ENNReal.ofReal_le_ofReal hP'

end
end JSP960.TrueFourCycle
