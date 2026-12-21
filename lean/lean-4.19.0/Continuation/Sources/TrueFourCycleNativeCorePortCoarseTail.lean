module

public import TrueFourCycleNativeLateLongDisabledRows
public import TrueFourCycleEffectiveRelativeCoreLifeTail
@[expose] public section

/-! Coarse private-port survival at any retained depth, with a local
removed-incidence budget. Unlike the relative port law, this can be
used before restricting the length of the entire named core. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open Filter Set
open scoped Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem eventually_native_half_depth_sees_full_private_rate :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, nativeTerminalDepth n / 2 ≤ d+1 →
      8*Real.exp 1*lowerCommonD n ≤ (d+1:ℕ) := by
  have hPower := eventual_const_rpow_absorption (c:=288) (a:=2*sharedCutEta)
    (b:=nativeTerminalTheta) (by norm_num [sharedCutEta,nativeTerminalTheta])
  filter_upwards [native_terminal_integer_bounds,hPower] with n hNum hPow
  dsimp only at hNum
  intro d hd
  have hE : Real.exp 1 ≤ 3 := by
    have h := Real.exp_bound' (x:=(1:ℝ)) (n:=3) (by norm_num) le_rfl (by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial_succ] at h
    linarith
  have hQ : (n:ℝ)^nativeTerminalTheta ≤ (nativeTerminalDepth n:ℝ) := Nat.le_ceil _
  have hHalf : nativeTerminalDepth n ≤ 3*(d+1) := by omega
  -- Pay the integer-division remainder with d+1 ≥ 1.
  have hHalfR : (nativeTerminalDepth n:ℝ) ≤ 3*((d+1:ℕ):ℝ) := by exact_mod_cast hHalf
  have hE' := mul_le_mul_of_nonneg_right hE (show 0≤lowerCommonD n by linarith [hNum.1])
  nlinarith only [hNum.2.1,hE',hQ,hHalfR,hPow]

set_option maxHeartbeats 6000000 in
theorem eventually_native_core_port_coarse_tail {a : ℝ} (ha : 0<a)
    (hThin : a≤2*(1/10000000000:ℝ)) (J : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (all : Finset Offer) (g : Graph),
      NativeTerminalEndpoint n a all g →
      ∀ (T : Offer) (ban : Finset Offer),
      let os := seedDisabledCatalog all g T
      let sub := trimOffers os ban
      (∀ e : CutEdge g,(incidence (os.toFinset\sub.toFinset) e.val).card≤J) →
      ∀ (B d : ℕ), nativeTerminalDepth n/2≤d+1 → d≤B →
      ∀ (e : HostEdge g) (s : ℝ), s∈Icc (0:ℝ) 1 →
        offLifetimeTail (nativeEffectivePortLifeLaw (os:=os) (B:=B) ban d e) s≤
          2*benchmark (lowerCommonD n) s := by
  classical
  have hJ : ∀ᶠ n : ℕ in atTop,((J+1:ℕ):ℝ)≤(n:ℝ)^(a/4) :=
    tendsto_natCast_atTop_atTop.eventually ((tendsto_rpow_atTop (by linarith : 0<a/4)).eventually_ge_atTop (((J+1:ℕ):ℝ)))
  have hSmall : ∀ᶠ n : ℕ in atTop,(n:ℝ)^(-a/4)≤1/5 :=
    by simpa only [neg_div] using (tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_neg_atTop (by linarith : 0<a/4)).eventually_le_const (by norm_num : (0:ℝ)<1/5)))
  filter_upwards [eventually_sharedIntegerCut_banned_singleton ha hThin,
    eventually_native_half_depth_sees_full_private_rate, hJ, hSmall] with n hCal hFuel hJ hSmall
  intro all g hG T ban os sub hLoc B d hd hdB e s hs
  let full := suffixCatalog all g
  have hFE : ∀ U∈full.toFinset,Eligible g U := fun U hU=>
    c4_suffix_catalog_eligible all g U (List.mem_toFinset.mp hU)
  have hSE : ∀ U∈sub.toFinset,Eligible g U := actual_open_link_trim_keeps_eligibility all g T ban
  have hSubEq : sub=trimOffers full ({T}∪ban) := trimOffers_twice _ _ _
  have hSub : sub.toFinset⊆full.toFinset := by
    rw [hSubEq]
    intro U hU
    exact List.mem_toFinset.mpr ((mem_trim_iff _ _ _).mp (List.mem_toFinset.mp hU)).1
  have hRm (f : CutEdge g) : ((incidence (full.toFinset\sub.toFinset) f.val).card:ℝ)≤((J+1:ℕ):ℝ) := by
    exact_mod_cast (native_omitting_seed_adds_at_most_one_trim_per_row all g T ban f.val).trans
      (Nat.add_le_add_right (hLoc f) 1)
  have hD : lowerCommonD n=wheelCutDensity n (n.choose 2:ℝ) (actualCut (1/10000000000) n) := by
    rw [lowerCommonD_matches_wheelDensity,wheel_completeMass_choose]; rfl
  have hCan : ∀ f∈g.toFinset,f.1<f.2 := fun f hf=>hG.canonical f (List.mem_toFinset.mp hf)
  have hLive : ∀ f∈g.toFinset,
      |((edgeHitChoices full.toFinset f).card:ℝ)-
          wheelCutDensity n (n.choose 2:ℝ) (actualCut (1/10000000000) n)|≤
        (n:ℝ)^(-a)*wheelCutDensity n (n.choose 2:ℝ) (actualCut (1/10000000000) n) := by
    intro f hf
    rw [←hD,show full.toFinset=liveProposals all g from by simp [full,suffixCatalog]]
    exact hG.live f hf
  have hW : wheelGuard n (actualCut (1/10000000000) n) (2^(33+1)-3) (n.choose 2:ℝ)
      ((n:ℝ)^(-a/4)) (actualCut (1/10000000000) n) g := by
    rw [←wheel_completeMass_choose,←lowerCommonM₀_matches_completeMass]
    exact hG.wheels
  let c := outsideSingleCall (os:=os) ban B e
  have hBig : 8*Real.exp 1*wheelCutDensity n (n.choose 2:ℝ) (actualCut (1/10000000000) n) ≤ (d+1:ℕ) := by
    rw [←hD]
    exact hFuel d hd
  have hC : d+1=0∨c.history.back.length+(d+1-1)≤B := Or.inr (by
    change 0+(d+1-1)≤B
    simpa using hdB)
  have hh := (hCal g full sub hFE hSE hSub hG.full_pool hCan hG.bounded hLive hW e
    (((J+1:ℕ):ℝ)) (by positivity) hJ hRm Unit B (d+1) hBig c e rfl rfl hC s hs).2
  rw [←hD] at hh
  rw [effective_core_native_port_life_tail_exact ban d e (by linarith [hs.2])]
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith only [hSmall])
    (by unfold benchmark; positivity))

end
end JSP960.TrueFourCycle
