module

public import BookJointSurvivalPhysicalThreshold
@[expose] public section

/-! Rare relative price of the wheel guard on the same original rank.
No successful codegree history is resampled or conditioned on. -/
namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly JSP960.BookSingleSurvival.IntegerCut
open Filter Asymptotics
open scoped Topology
noncomputable section

theorem eventually_wheel_squared_log_budget (R : ℕ) {a K : ℝ} (ha : 0 < a) (hK : 0 ≤ K) :
    ∀ᶠ x : ℝ in atTop, ∀ M d δ L : ℝ,
      x^a ≤ M → x^a ≤ d → 0 ≤ δ → δ ≤ x^(-a) → 0 ≤ L → L ≤ K*Real.log x →
      ∀ r ≤ R, wheelLinearConstant r M d δ * L ≤ x^(-a/4)/4 ∧
        8*wheelQuadraticConstant r*L*((4*Real.log x)*Real.log x) ≤ d*(x^(-a/4))^2 := by
  let P (r : ℕ) (x : ℝ) := ∀ d L : ℝ,
      x^a ≤ d → L ≤ K*Real.log x →
      8*wheelQuadraticConstant r*L*((4*Real.log x)*Real.log x) ≤ d*(x^(-a/4))^2
  have hEach (r : ℕ) : ∀ᶠ x in atTop, P r x := by
    have hA : 0 ≤ wheelQuadraticConstant r := by
      unfold wheelQuadraticConstant normalizedWheelJump
      positivity
    have hquad := (IsLittleO.const_mul_left (isLittleO_log_rpow_rpow_atTop (3:ℝ)
      (show 0 < a/2 by linarith)) (32*wheelQuadraticConstant r*K)).bound
      (show (0:ℝ)<1 by norm_num)
    filter_upwards [hquad,eventually_ge_atTop (1:ℝ)] with x h hx d L hd hL
    have hxp : 0 < x := by linarith
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at h
    calc
      _ ≤ 8*wheelQuadraticConstant r*(K*Real.log x)*((4*Real.log x)*Real.log x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by positivity)) (by positivity)
      _ = (32*wheelQuadraticConstant r*K)*(Real.log x)^3 := by ring
      _ ≤ x^(a/2) := by
        rw [show (Real.log x)^(3:ℝ) = (Real.log x)^(3:ℕ) from Real.rpow_natCast _ 3,one_mul] at h
        exact h
      _ = x^a*(x^(-a/4))^2 := by
        rw [←Real.rpow_natCast,←Real.rpow_mul hxp.le,←Real.rpow_add hxp]
        congr 1
        norm_num
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hd (sq_nonneg _)
  have hP := (eventually_all_finset (Finset.range (R+1)) (p:=P)).mpr (fun r _ => hEach r)
  have hBase := eventually_wheel_polynomial_budget R ha hK (show (0:ℝ) ≤ 0 by norm_num)
  filter_upwards [hP,hBase] with x h hBase M d δ L hM hd hδ hδm hL hLm r hr
  exact ⟨(hBase M d δ L hM hd hδ hδm hL hLm r hr).1,
    h r (Finset.mem_range.mpr (by omega)) d L hd hLm⟩

def canonicalWheelGate (n : ℕ) (a : ℝ) : ℕ → Graph → Prop :=
  wheelGuard n (lowerCommonSteps n) (sharedWheelOrder-3) (lowerCommonM₀ n) ((n:ℝ)^(-a/4))

set_option maxHeartbeats 1000000 in
theorem eventually_canonical_wheel_bad_hit_rare {a : ℝ} (ha : 0 < a)
    (haThin : a ≤ 2*sharedCutEta) :
    ∀ᶠ n : ℕ in atTop,
      trackingHit (physicalCompleteOffers n) ∅
        (fun z => ¬canonicalLiveRowGuard n ((n:ℝ)^(-a)) z.index z.graph)
        (fun z => ¬canonicalWheelGate n a z.index z.graph) (lowerCommonSteps n)
          (physicalCompleteTrackingState n) ≤
          (n:ℝ)*((sharedWheelOrder-3)+1:ℕ)*(n:ℝ)^(-(4*Real.log (n:ℝ))) := by
  let R := sharedWheelOrder-3
  let ε := sharedCutEta
  have hε : ε < (1:ℝ)/2 := by unfold ε; norm_num [sharedCutEta]
  have hε0 : 0 ≤ ε := by linarith
  let b : ℝ := (2*(R+3):ℕ)
  have hb6 : (6:ℝ) ≤ b := by unfold b; exact_mod_cast (show 6 ≤ 2*(R+3) by omega)
  have hNcast : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hMass := hNcast.eventually (wheel_integerCut_mass_large (show a < 3/2+ε by linarith))
  have hBudget := hNcast.eventually (eventually_wheel_squared_log_budget R ha (show (0:ℝ) ≤ 2 by norm_num))
  have hFit := hNcast.eventually ((tendsto_rpow_atTop ha).eventually_ge_atTop (6*b))
  have hLog := hNcast.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1)
  filter_upwards [hMass,hBudget,hFit,hLog,eventually_ge_atTop (12:ℕ)] with
    n hM0raw hBudgetN hFitN hLogN hn
  let x := (n:ℝ)
  let H := lowerCommonSteps n
  let m₀ := lowerCommonM₀ n
  let δ := x^(-a)
  let D := wheelCutDensity n m₀
  let η := x^(-a/4)
  let M := x^(3/2+ε)/4
  let d := x^(2*ε)
  let L := 2*Real.log x
  let Δ (i : ℕ) := ⌊2*D i⌋₊
  let T := physicalCompleteOffers n
  let s := physicalCompleteTrackingState n
  let stop := fun z : TrackingState => ¬canonicalLiveRowGuard n δ z.index z.graph
  let hit := fun z : TrackingState => ¬canonicalWheelGate n a z.index z.graph
  have hx1 : 1 ≤ x := by unfold x; exact_mod_cast (show 1 ≤ n by omega)
  have hx0 : 0 < x := by linarith
  have hxapos := Real.rpow_pos_of_pos hx0 a
  have hM0 : 0 < M := hxapos.trans_le hM0raw
  have hD0 : 0 < d := Real.rpow_pos_of_pos hx0 _
  have hDa : x^a ≤ d := Real.rpow_le_rpow_of_exponent_le hx1 haThin
  have hFitM : 6*b ≤ M := hFitN.trans hM0raw
  have hFitD : 2*b ≤ d := (show 2*b ≤ 6*b by linarith).trans (hFitN.trans hDa)
  have hδ0 : 0 ≤ δ := Real.rpow_nonneg hx0.le _
  have hδHalf : δ ≤ 1/2 := by
    unfold δ
    rw [Real.rpow_neg hx0.le,←one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith : (2:ℝ) ≤ x^a)
  have hη0 : 0 ≤ η := Real.rpow_nonneg hx0.le _
  have hη1 : η ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have hL : 1 ≤ L := by
    change 1 ≤ Real.log x at hLogN
    unfold L
    linarith
  have hDL (i : ℕ) (hi : i ≤ H) : M ≤ wheelCutMass m₀ i ∧ d ≤ D i := by
    have hh := wheel_integerCut_corridor hn hε0 hε.le i hi
    exact ⟨hh.1,hh.2.2.1⟩
  have hMcut : 0 < wheelCutMass m₀ H := hM0.trans_le (hDL H le_rfl).1
  have hSteps (i : ℕ) (hi : i < H) :
      M ≤ wheelCutMass m₀ i ∧ d ≤ D i ∧ 0 ≤ δ ∧ δ ≤ 1/2 ∧ δ ≤ δ ∧
      1 ≤ Δ i ∧ (Δ i:ℝ) ≤ 2*D i := by
    obtain ⟨h1,h2⟩ := hDL i hi.le
    have hD := hD0.trans_le h2
    refine ⟨h1,h2,hδ0,hδHalf,le_rfl,?_,Nat.floor_le (by positivity)⟩
    apply (Nat.le_floor_iff (by positivity)).mpr
    push_cast
    linarith only [h2,hFitD,hb6]
  have hB (r : ℕ) (hr : r ≤ R) :=
    hBudgetN M d δ L hM0raw hDa hδ0 le_rfl (by linarith : 0 ≤ L) le_rfl r hr
  have hHit (z : TrackingState) (hz : hit z) : z.index ≤ H := by
    by_contra! hh
    exact hz (Or.inl hh)
  rw [show trackingHit T ∅ stop hit H s =
      trackingHit T ∅ (fun z => stop z ∨ H ≤ z.index) hit H s
      from trackingHit_accepted_cutoff T ∅ stop hit H hHit H H s le_rfl (by simp [s,physicalCompleteTrackingState])]
  apply (trackingHit_mono T ∅ _ hit
    (fun z => ∃ (u : Fin n) (r : ℕ), r ≤ R ∧ z.index ≤ H ∧
       (1+η)*(D z.index)^(r+3) ≤ ((motifLive (Finset.univ : Finset (WheelEmbedding n r u.1))
         wheelRequired z.graph).card:ℝ)) ?_ H s).trans
  · apply wheel_upper_joint_horizon n H R T stop (fun _ => δ) Δ s rfl (by omega)
      hMcut hM0 hD0 hδ0 hη0 hη1 hL (wheel_integerCut_log_span hn hε0 hε.le)
      hFitM hFitD hSteps (fun r hr => (hB r hr).1) (fun r hr => (hB r hr).2)
    intro z hz hi
    have hg : canonicalLiveRowGuard n δ z.index z.graph := Classical.byContradiction hz
    obtain ⟨_,hR,hRow⟩ := hg
    have hs : physicalCompleteStateOK n z := hR
    refine ⟨hs.1,physicalCompleteStateOK_realMass hs,fun e he => (hs.2.2 e (List.mem_toFinset.mp he)).1.ne,
      fun t ht => physicalCompleteStateOK_pool hs ht,fun e he => ⟨hRow e he,?_⟩⟩
    have hd : 0 < D z.index := hD0.trans_le (hDL z.index hi.le).2
    apply (Nat.le_floor_iff (by positivity)).mpr
    have hh := (abs_le.mp (hRow e he)).2
    have h := mul_le_mul_of_nonneg_right hδHalf hd.le
    linarith
  · intro z hz
    have hz1 := hHit z hz
    have hw : ¬∀ (u : Fin n) (r : ℕ), r ≤ R →
      ((motifLive (Finset.univ : Finset (WheelEmbedding n r u.1))
          wheelRequired z.graph).card:ℝ) < (1+η)*(D z.index)^(r+3) := fun h => hz (Or.inr h)
    push Not at hw
    obtain ⟨u,r,hr,hwr⟩ := hw
    exact ⟨u,r,hr,hz1,hwr⟩

end
end JSP960.BookJointSurvival.Timeline
