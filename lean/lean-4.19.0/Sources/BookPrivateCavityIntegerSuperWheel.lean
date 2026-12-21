module

public import BookPrivateCavityIntegerWheel
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival.IntegerCut
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival JSP960.RemovalTerminalLaw
open Filter Real Asymptotics
open JSP960.BookSingleSurvival.AnnealFixed
open scoped BigOperators Topology
noncomputable local instance : DecidableEq Offer := Classical.decEq _

theorem eventually_wheel_logSquared_budget
    (R : ℕ) {a K : ℝ} (ha : 0 < a) (hK : 0 ≤ K) :
    ∀ᶠ x : ℝ in atTop, ∀ M d δ L : ℝ,
      x^a ≤ M → x^a ≤ d → 0 ≤ δ → δ ≤ x^(-a) → 0 ≤ L → L ≤ K*Real.log x →
      ∀ r ≤ R,
        wheelLinearConstant r M d δ * L ≤ x^(-a/4)/4 ∧
        8*wheelQuadraticConstant r*L*(Real.log x*Real.log x) ≤ d*(x^(-a/4))^2 := by
  let P (r : ℕ) (x : ℝ) := ∀ M d δ L : ℝ,
      x^a ≤ M → x^a ≤ d → 0 ≤ δ → δ ≤ x^(-a) → 0 ≤ L → L ≤ K*Real.log x →
        wheelLinearConstant r M d δ * L ≤ x^(-a/4)/4 ∧
        8*wheelQuadraticConstant r*L*(Real.log x*Real.log x) ≤ d*(x^(-a/4))^2
  have hSingle (r : ℕ) : ∀ᶠ x : ℝ in atTop, P r x := by
    let b : ℝ := (2*(r+3):ℕ)
    let B : ℝ := 4*(5*b^2+4*b)
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have hB : 0 ≤ B := by unfold B; positivity
    have hA : 0 ≤ wheelQuadraticConstant r := by
      unfold wheelQuadraticConstant normalizedWheelJump
      positivity
    have hlinear := (IsLittleO.const_mul_left (isLittleO_log_rpow_atTop (show 0 < (3*a/4) by linarith)) (B*K)).bound (show (0:ℝ)<1/4 by norm_num)
    have hquad := (IsLittleO.const_mul_left (isLittleO_log_rpow_rpow_atTop (3:ℝ) (show 0 < a/2 by linarith))
      (8*wheelQuadraticConstant r*K)).bound (show (0:ℝ)<1 by norm_num)
    filter_upwards [hlinear,hquad,eventually_ge_atTop (1:ℝ)] with x hlin hquad hx M d δ L hM hd hδ hδx hL hLK
    have hxp : 0 < x := by linarith
    have hxap : 0 < x^a := Real.rpow_pos_of_pos hxp _
    have hxan : 0 ≤ x^(-a) := (Real.rpow_pos_of_pos hxp _).le
    have hxlog : 0 ≤ Real.log x := Real.log_nonneg hx
    have h1 : 1/M ≤ x^(-a) := by
      rw [Real.rpow_neg hxp.le,← one_div]
      exact div_le_div_of_nonneg_left (by norm_num) hxap hM
    have h2 : 1/d ≤ x^(-a) := by
      rw [Real.rpow_neg hxp.le,← one_div]
      exact div_le_div_of_nonneg_left (by norm_num) hxap hd
    have hlinC : wheelLinearConstant r M d δ ≤ B*x^(-a) := by
      have hM' := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 3*b^2 by positivity)
      have hD' := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2*b^2 by positivity)
      have hΔ' := mul_le_mul_of_nonneg_left hδx (show 0 ≤ 4*b by positivity)
      change 4*(3*b^2/M+4*b*δ+2*b^2/d) ≤ 4*(5*b^2+4*b)*x^(-a)
      simp only [div_eq_mul_inv,one_mul] at hM' hD' ⊢
      nlinarith only [hM',hD',hΔ']
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at hlin hquad
    rw [show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast] at hquad
    constructor
    · calc
        _ ≤ (B*x^(-a))*L := mul_le_mul_of_nonneg_right hlinC hL
        _ ≤ (B*x^(-a))*(K*Real.log x) := mul_le_mul_of_nonneg_left hLK (by positivity)
        _ = (B*K*Real.log x)*x^(-a) := by ring
        _ ≤ (1/4)*x^(3*a/4)*x^(-a) := mul_le_mul_of_nonneg_right hlin hxan
        _ = x^(-a/4)/4 := by
          rw [mul_assoc,← Real.rpow_add hxp,show 3*a/4 + -a = -a/4 by ring]; ring
    · calc
        _ ≤ 8*wheelQuadraticConstant r*(K*Real.log x)*(Real.log x*Real.log x) := by
          have hm := mul_le_mul_of_nonneg_left hLK (show 0 ≤ 8*wheelQuadraticConstant r by positivity)
          exact mul_le_mul_of_nonneg_right hm (by positivity)
        _ = (8*wheelQuadraticConstant r*K)*(Real.log x)^3 := by ring
        _ ≤ x^(a/2) := by simpa using hquad
        _ = x^a*(x^(-a/4))^2 := by
          rw [← Real.rpow_natCast,← Real.rpow_mul hxp.le,← Real.rpow_add hxp]
          congr 1
          norm_num
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hd (sq_nonneg _)
  have hAll := (eventually_all_finset (Finset.range (R+1)) (p:=P)).mpr (fun r _ => hSingle r)
  filter_upwards [hAll] with x hx M d δ L hM hd hδ hδx hL hLK r hr
  exact hx r (Finset.mem_range.mpr (by omega)) M d δ L hM hd hδ hδx hL hLK

theorem eventually_integerCut_logSquared_wheel_prefix
    (R : ℕ) {a ε : ℝ} (ha : 0 < a) (haε : a ≤ 2*ε) (hε : ε < 1/2) :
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
      1-ρ-x*(R+1:ℕ)*x^(-Real.log x) ≤ guardedQueryMass T ∅
        (fun i g => good i g ∧ wheelGuard N H R m₀ (x^(-a/4)) i g) (fun _ => 1) H s.index s.graph := by
  classical
  have hε0 : 0 ≤ ε := by linarith
  let b : ℝ := (2*(R+3):ℕ)
  have hb6 : (6:ℝ) ≤ b := by
    change (6:ℝ) ≤ ((2*(R+3):ℕ):ℝ)
    exact_mod_cast (show 6 ≤ 2*(R+3) by omega)
  have hNcast : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hMass := hNcast.eventually (wheel_integerCut_mass_large (show a < 3/2+ε by linarith))
  have hbudget := hNcast.eventually (eventually_wheel_logSquared_budget R ha (show (0:ℝ) ≤ 2 by norm_num))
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

