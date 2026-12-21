module

public import BookPrivateCavityIntegerCut
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival.IntegerCut
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival JSP960.RemovalTerminalLaw
open Filter Real Asymptotics
open JSP960.BookSingleSurvival.AnnealFixed
open scoped BigOperators Topology
noncomputable local instance : DecidableEq Offer := Classical.decEq _

theorem wheel_integerCut_mass_large {ε a : ℝ} (ha : a<3/2+ε) :
    ∀ᶠ x : ℝ in atTop, x^a≤x^(3/2+ε)/4 := by
  have h := (tendsto_rpow_atTop (sub_pos.mpr ha)).eventually_ge_atTop 4
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with x hx hx0
  have hh := mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hx0.le a)
  rw [← Real.rpow_add hx0,show 3/2+ε-a+a=3/2+ε by ring] at hh
  linarith only [hh]

theorem eventually_integerCut_guarded_wheel_prefix
    (R : ℕ) {a ε q : ℝ} (ha : 0 < a) (haε : a ≤ 2*ε) (hε : ε < 1/2) (hq : 0 ≤ q) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (T : Finset Offer) (good : ℕ → Graph → Prop) (s : TrackingState), s.index=0 →
      let x := (N:ℝ)
      let H := actualCut ε N
      let m₀ := (N.choose 2:ℝ)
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
  have hMass := hNcast.eventually (wheel_integerCut_mass_large (show a < 3/2+ε by linarith))
  have hbudget := hNcast.eventually (eventually_wheel_polynomial_budget R ha (show (0:ℝ) ≤ 2 by norm_num) hq)
  have hfit := hNcast.eventually ((tendsto_rpow_atTop ha).eventually_ge_atTop (6*b))
  have hlog := hNcast.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1)
  filter_upwards [hMass,hbudget,hfit,hlog,eventually_ge_atTop (12:ℕ)] with
    N hMassN hbudgetN hfitN hlogN hN
  intro T good s h0
  dsimp only
  intro ρ hState hGuard
  let x := (N:ℝ)
  let H := actualCut ε N
  let m₀ := (N.choose 2:ℝ)
  let δ := x^(-a)
  let D := wheelCutDensity N m₀
  let η := x^(-a/4)
  let M := x^(3/2+ε)/4
  let d := x^(2*ε)
  let L := 2*Real.log x
  let Δ (i : ℕ) := ⌊2*D i⌋₊
  have hx2 : 2 ≤ x := by change (2:ℝ) ≤ (N:ℝ); exact_mod_cast (show 2≤N by omega)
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
  have hMcut : 0 < wheelCutMass m₀ H := hM0.trans_le (wheel_integerCut_corridor hN hε0 hε.le H le_rfl).1
  have hDL (i : ℕ) (hi : i ≤ H) : M ≤ wheelCutMass m₀ i ∧ d ≤ D i := by
    have h := wheel_integerCut_corridor hN hε0 hε.le i hi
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
    hMcut hM0 hD0 hδ0 hη0 hη1 hL (wheel_integerCut_log_span hN hε0 hε.le)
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

