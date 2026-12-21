module

public import BookPrivateCavityGuardedWheelPrefix
public import BookPrivateCavityWheelAsymptotic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter Asymptotics
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.AnnealFixed
open scoped BigOperators

noncomputable def completeMass (x : ℝ) : ℝ := x*(x-1)/2
noncomputable def thinTargetMass (ε x : ℝ) : ℝ := x^(3/2+ε)/2
noncomputable def thinAcceptedSteps (ε x : ℝ) : ℕ :=
  ⌊(completeMass x-thinTargetMass ε x)/3⌋₊

theorem eventually_thin_target_under_complete {ε : ℝ} (hε : ε < 1/2) :
    ∀ᶠ x : ℝ in atTop, thinTargetMass ε x ≤ completeMass x := by
  have hh := (tendsto_rpow_atTop (show 0 < 1/2-ε by linarith)).eventually_ge_atTop 2
  filter_upwards [hh,eventually_ge_atTop (2:ℝ)] with x hpow hx
  have hx0 : 0 < x := by linarith
  have h := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hx0.le (3/2+ε))
  rw [← Real.rpow_add hx0,show (1/2-ε)+(3/2+ε)=2 by ring,Real.rpow_two] at h
  have he := mul_le_mul_of_nonneg_left (show x/2 ≤ x-1 by linarith) hx0.le
  unfold thinTargetMass completeMass
  nlinarith only [h,he]

theorem thin_mass_floor_window {ε x : ℝ} (h : thinTargetMass ε x ≤ completeMass x) :
    thinTargetMass ε x ≤ wheelCutMass (completeMass x) (thinAcceptedSteps ε x) ∧
    wheelCutMass (completeMass x) (thinAcceptedSteps ε x) < thinTargetMass ε x+3 := by
  let y := (completeMass x-thinTargetMass ε x)/3
  have hy : 0 ≤ y := by unfold y; linarith
  have hL : (⌊y⌋₊:ℝ) ≤ y := Nat.floor_le hy
  have hU : y < (⌊y⌋₊:ℝ)+1 := Nat.lt_floor_add_one y
  change thinTargetMass ε x ≤ completeMass x-3*(⌊y⌋₊:ℝ) ∧
    completeMass x-3*(⌊y⌋₊:ℝ) < thinTargetMass ε x+3
  unfold y at hL hU
  exact ⟨by linarith only [hL],by linarith only [hU]⟩

theorem thin_cut_codegree_bounds {ε x : ℝ} (h : thinTargetMass ε x ≤ completeMass x)
    (hx : 2 ≤ x) {i : ℕ} (hi : i ≤ thinAcceptedSteps ε x) :
    thinTargetMass ε x ≤ wheelCutMass (completeMass x) i ∧
    wheelCutMass (completeMass x) i ≤ completeMass x ∧
    x^(2*ε) ≤ x*(wheelCutMass (completeMass x) i/completeMass x)^2 ∧
    x*(wheelCutMass (completeMass x) i/completeMass x)^2 ≤ x := by
  have hx0 : 0 < x := by linarith
  have hM0 : 0 < completeMass x := by
    unfold completeMass
    exact div_pos (mul_pos hx0 (by linarith)) (by norm_num)
  let m := wheelCutMass (completeMass x) i
  have hm : thinTargetMass ε x ≤ m := (thin_mass_floor_window h).1.trans (by
    unfold m wheelCutMass
    have hh : (i:ℝ) ≤ thinAcceptedSteps ε x := by exact_mod_cast hi
    linarith)
  have hmUp : m ≤ completeMass x := by unfold m wheelCutMass; linarith [show (0:ℝ) ≤ i by positivity]
  have hm0 : 0 ≤ m := (show 0 ≤ thinTargetMass ε x by unfold thinTargetMass; positivity).trans hm
  have hp0 : 0 ≤ m/completeMass x := div_nonneg hm0 hM0.le
  have hp1 : m/completeMass x ≤ 1 := (div_le_one hM0).mpr hmUp
  refine ⟨hm,hmUp,?_,?_⟩
  · have hM : completeMass x ≤ x^2/2 := by
      unfold completeMass
      nlinarith only [hx0.le]
    have hρ : x^(-1/2+ε) ≤ m/completeMass x := by
      apply (le_div_iff₀ hM0).mpr
      refine (mul_le_mul_of_nonneg_left hM (Real.rpow_nonneg hx0.le _)).trans ?_
      have he : x^(-1/2+ε)*(x^2/2) = thinTargetMass ε x := by
        unfold thinTargetMass
        rw [← mul_div_assoc,← Real.rpow_two,← Real.rpow_add hx0,
          show (-1/2+ε)+2=3/2+ε by ring]
      exact he.trans_le hm
    have hP := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.rpow_nonneg hx0.le _) hρ 2) hx0.le
    have hp : x*(x^(-1/2+ε))^2 = x^(2*ε) := by
      rw [← Real.rpow_two,← Real.rpow_mul hx0.le,
        show x*x^((-1/2+ε)*2) = x^(1:ℝ)*x^((-1/2+ε)*2) by rw [Real.rpow_one],
        ← Real.rpow_add hx0,show 1+(-1/2+ε)*2=2*ε by ring]
    exact hp ▸ hP
  · simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ hp0 hp1 (n:=2)) hx0.le

theorem thin_cut_log_span {ε x : ℝ} (hε : 0 ≤ ε) (hx : 2 ≤ x)
    (h : thinTargetMass ε x ≤ completeMass x) :
    Real.log (completeMass x) -
      Real.log (wheelCutMass (completeMass x) (thinAcceptedSteps ε x)) ≤ 2*Real.log x := by
  have hx0 : 0 < x := by linarith
  have hL : 1 ≤ wheelCutMass (completeMass x) (thinAcceptedSteps ε x) := by
    have h1 : x^(1:ℝ) ≤ x^(3/2+ε) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_one] at h1
    have h2 : 1 ≤ thinTargetMass ε x := by unfold thinTargetMass; linarith
    exact h2.trans (thin_mass_floor_window h).1
  have hM0 : 0 < completeMass x := by
    unfold completeMass
    exact div_pos (mul_pos hx0 (by linarith)) (by norm_num)
  have hM : completeMass x ≤ x^2 := by
    unfold completeMass
    nlinarith [sq_nonneg x]
  have hlog := Real.log_le_log hM0 hM
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have hLog := Real.log_nonneg hL
  linarith only [hlog,hLog]

theorem thin_mass_large {ε a : ℝ} (ha : a < 3/2+ε) :
    ∀ᶠ x : ℝ in atTop, x^a ≤ thinTargetMass ε x := by
  have h := (tendsto_rpow_atTop (sub_pos.mpr ha)).eventually_ge_atTop 2
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with x hx hx0
  have hh := mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hx0.le a)
  rw [← Real.rpow_add hx0,sub_add_cancel] at hh
  unfold thinTargetMass
  linarith

theorem ordinary_choices_live_of_codegree
    (T : Finset Offer) (g : Graph) {D δ : ℝ} (hD : 0 < D) (hδ : δ < 1)
    (hg : g.toFinset.Nonempty)
    (hRow : ∀ e ∈ g.toFinset,
      |((edgeHitChoices (liveProposals T g) e).card:ℝ)-D| ≤ δ*D) :
    (ordinaryChoices T g ∅).Nonempty := by
  obtain ⟨e,he⟩ := hg
  have hh := (abs_le.mp (hRow e he)).1
  have hp := mul_pos (sub_pos.mpr hδ) hD
  have hc : (0:ℝ) < (edgeHitChoices (liveProposals T g) e).card := by nlinarith only [hh,hp]
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hc)
  rw [ordinary_choices_empty_eq_live T g]
  exact ⟨u,(Finset.mem_filter.mp hu).1⟩

/-- Fix the manuscript floor cut, not an unspecified comparable horizon.
Only the high-probability graph/codegree guard is external to the wheel
estimate; all thin-cut wheel scale, floor and concentration constants are
selected inside Lean. -/
theorem eventually_thin_guarded_wheel_prefix
    (R : ℕ) {a ε q : ℝ} (ha : 0 < a) (haε : a ≤ 2*ε) (hε : ε < 1/2) (hq : 0 ≤ q) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (T : Finset Offer) (good : ℕ → Graph → Prop) (s : TrackingState), s.index=0 →
      let x := (N:ℝ)
      let H := thinAcceptedSteps ε x
      let m₀ := completeMass x
      let δ := x^(-a)
      ∀ ρ : ℝ,
      (∀ (z : TrackingState), good z.index z.graph → z.index < H →
        z.graph.Nodup ∧ wheelCutMass m₀ z.index = (z.graph.toFinset.card:ℝ) ∧
        (∀ e ∈ z.graph.toFinset,e.1 ≠ e.2) ∧
        (∀ t, Eligible z.graph t → t ∈ T) ∧
        (∀ e ∈ z.graph.toFinset,
          |((edgeHitChoices (liveProposals T z.graph) e).card:ℝ)-wheelCutDensity N m₀ z.index|
            ≤ δ*wheelCutDensity N m₀ z.index)) →
      trackingHit T ∅ (fun z => H ≤ z.index) (fun z => ¬good z.index z.graph) H s ≤ ρ →
      1-ρ-x*(R+1:ℕ)*x^(-q) ≤ guardedQueryMass T ∅
        (fun i g => good i g ∧ wheelGuard N H R m₀ (x^(-a/4)) i g) (fun _ => 1) H s.index s.graph := by
  classical
  have hε0 : 0 ≤ ε := by linarith
  let b : ℝ := (2*(R+3):ℕ)
  have hb6 : (6:ℝ) ≤ b := by
    change (6:ℝ) ≤ ((2*(R+3):ℕ):ℝ)
    exact_mod_cast (show 6 ≤ 2*(R+3) by omega)
  have hNcast : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hcut := hNcast.eventually (eventually_thin_target_under_complete hε)
  have hMass := hNcast.eventually (thin_mass_large (show a < 3/2+ε by linarith))
  have hbudget := hNcast.eventually (eventually_wheel_polynomial_budget R ha (show (0:ℝ) ≤ 2 by norm_num) hq)
  have hfit := hNcast.eventually ((tendsto_rpow_atTop ha).eventually_ge_atTop (6*b))
  have hlog := hNcast.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1)
  filter_upwards [hcut,hMass,hbudget,hfit,hlog,eventually_ge_atTop (2:ℕ)] with
    N hcutN hMassN hbudgetN hfitN hlogN hN
  intro T good s h0
  dsimp only
  intro ρ hState hGuard
  let x := (N:ℝ)
  let H := thinAcceptedSteps ε x
  let m₀ := completeMass x
  let δ := x^(-a)
  let D := wheelCutDensity N m₀
  let η := x^(-a/4)
  let M := thinTargetMass ε x
  let d := x^(2*ε)
  let L := 2*Real.log x
  let Δ (i : ℕ) := ⌊2*D i⌋₊
  have hx2 : 2 ≤ x := by change (2:ℝ) ≤ (N:ℝ); exact_mod_cast hN
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hxa : 0 < x^a := Real.rpow_pos_of_pos hx0 _
  have hM0 : 0 < M := hxa.trans_le hMassN
  have hD0 : 0 < d := Real.rpow_pos_of_pos hx0 _
  have hDa : x^a ≤ d := Real.rpow_le_rpow_of_exponent_le hx1 haε
  have hFitM : 6*b ≤ M := hfitN.trans hMassN
  have hFitD : 2*b ≤ d := (show 2*b ≤ 6*b by linarith).trans (hfitN.trans hDa)
  have hδ0 : 0 ≤ δ := Real.rpow_nonneg hx0.le _
  have hδHalf : δ ≤ 1/2 := by
    unfold δ
    rw [Real.rpow_neg hx0.le,← one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith : (2:ℝ) ≤ x^a)
  have hη0 : 0 ≤ η := Real.rpow_nonneg hx0.le _
  have hη1 : η ≤ 1 := by
    unfold η
    rw [← Real.rpow_zero x]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hL : 1 ≤ L := by unfold L; linarith
  have hMcut : 0 < wheelCutMass m₀ H := hM0.trans_le (thin_mass_floor_window hcutN).1
  have hDL (i : ℕ) (hi : i ≤ H) : M ≤ wheelCutMass m₀ i ∧ d ≤ D i := by
    have h := thin_cut_codegree_bounds hcutN hx2 hi
    exact ⟨h.1,h.2.2.1⟩
  have hSteps (i : ℕ) (hi : i < H) :
      M ≤ wheelCutMass m₀ i ∧ d ≤ D i ∧ 0 ≤ δ ∧ δ ≤ 1/2 ∧ δ ≤ δ ∧
      1 ≤ Δ i ∧ (Δ i:ℝ) ≤ 2*D i := by
    obtain ⟨h1,h2⟩ := hDL i hi.le
    have hd : 0 < D i := hD0.trans_le h2
    refine ⟨h1,h2,hδ0,hδHalf,le_rfl,?_,Nat.floor_le (by positivity)⟩
    apply (Nat.le_floor_iff (by positivity)).mpr
    push_cast
    linarith only [h2,hFitD,hb6]
  have hB (r : ℕ) (hr : r ≤ R) :=
    hbudgetN M d δ L hMassN hDa hδ0 le_rfl (by linarith : 0 ≤ L) le_rfl r hr
  have hNoExhaust (z : TrackingState) (hg : good z.index z.graph) (hi : z.index < H) :
      (ordinaryChoices T z.graph ∅).Nonempty := by
    obtain ⟨_,hm,_,_,hC⟩ := hState z hg hi
    have hz : (0:ℝ) < z.graph.toFinset.card :=
      hm ▸ hM0.trans_le (hDL z.index hi.le).1
    exact ordinary_choices_live_of_codegree T z.graph (hD0.trans_le (hDL z.index hi.le).2)
      (by linarith : δ < 1) (Finset.card_pos.mp (Nat.cast_pos.mp hz)) hC
  have hGuardEq : guardFailure T good H = (fun z => ¬good z.index z.graph) := by
    funext z
    apply propext
    constructor
    · rintro (hh | ⟨hi,he⟩)
      · exact hh
      · exact fun hg => he (hNoExhaust z hg hi)
    · exact Or.inl
  have hGuard' : trackingHit T ∅ (fun z => H ≤ z.index) (guardFailure T good H) H s ≤ ρ := by
    rw [hGuardEq]
    exact hGuard
  apply guarded_unit_prefix_wheel_lower N H R T good (fun _ => δ) Δ s h0 (by omega)
    hMcut hM0 hD0 hδ0 hη0 hη1 hL (thin_cut_log_span hε0 hx2 hcutN)
    hFitM hFitD hSteps (fun r hr => (hB r hr).1) (fun r hr => (hB r hr).2) _ hGuard'
  intro z hg hi
  obtain ⟨hNo,hm,hl,hp,hC⟩ := hState z hg hi
  refine ⟨hNo,hm,hl,hp,fun e he => ⟨hC e he,?_⟩⟩
  have hz : 0 < D z.index := hD0.trans_le (hDL z.index hi.le).2
  apply (Nat.le_floor_iff (by positivity)).mpr
  have hh := (abs_le.mp (hC e he)).2
  have h := mul_le_mul_of_nonneg_right hδHalf hz.le
  linarith

end JSP960.BookPrivateCavity

