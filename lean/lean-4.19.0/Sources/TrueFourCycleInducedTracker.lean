module

public import BookJointSurvivalRelativeInducedSlack
public import BookJointSurvivalCanonicalGuard
public import BookJointSurvivalPaddedRates
@[expose] public section

/-! The same actual accepted prefix used for the maximum codegree
proof supplies an induced-neighborhood bound on *all* support widths;
its additional failure under the original rank law is superpolynomial.
Only the scalar padding loss imposes a size restriction later. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut JSP960.CodegreeMomentAssembly Filter
open JSP960.BookJointSurvival.Timeline
open scoped Topology
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P
local instance : DecidableEq Offer := Classical.decEq _

theorem shared_c4_induced_tracker_all_caps {n : ℕ} (cap : ℕ) {u δ : ℝ}
    (T : Finset Offer) (g : Graph) (base : ℕ → Graph → Prop)
    (hB : SharedCutBaseData n u δ T g base)
    (hm : 0 < lowerCommonM₀ n-3*(lowerCommonSteps n:ℝ)) :
    InducedSpreadTracker T (sharedEnhancedGuard n base) cap (lowerCommonSteps n)
      n (lowerCommonM₀ n) δ (lowerCommonEll n) := by
  constructor
  intro i G hG
  obtain ⟨hi,hN,hC,hE,hLab,hRow⟩ := hB.point i G hG.1
  have hL : ∀ e ∈ G.toFinset, e.1 ∈ Finset.range n ∧ e.2 ∈ Finset.range n := by
    intro e he
    obtain ⟨h1,h2⟩ := hLab e (List.mem_toFinset.mp he)
    exact ⟨Finset.mem_range.mpr (h1.trans h2),Finset.mem_range.mpr h2⟩
  have hh : (i:ℝ) ≤ (lowerCommonSteps n:ℝ) := by exact_mod_cast hi
  have hm₀ : 0 < lowerCommonM₀ n := by linarith [Nat.cast_nonneg (α:=ℝ) (lowerCommonSteps n)]
  have hp : 0 ≤ (lowerCommonM₀ n-3*(i:ℝ))/lowerCommonM₀ n := div_nonneg (by linarith) hm₀.le
  refine ⟨hi,hN,hC,hE,fun e he => (hLab e he).1,hRow,?_⟩
  intro U _ _
  exact all_induced_bounds_of_no_labeled_failure _ _ _ _ _ _ hi (sq_nonneg _) hp hL hG.2 U

set_option maxHeartbeats 800000 in
theorem eventually_c4_induced_gate_cost {u : ℝ} (hu : 0 < u) (A : ℝ)
    (δ : ℕ → ℝ) (hδ : ∀ᶠ n : ℕ in atTop, 0 ≤ δ n ∧ δ n ≤ (n:ℝ)^(-u))
    (T : ℕ → Finset Offer) (g : ℕ → Graph) (base : ℕ → ℕ → Graph → Prop)
    (hBase : ∀ᶠ n : ℕ in atTop, SharedCutBaseData n u (δ n) (T n) (g n) (base n)) :
    ∀ᶠ n : ℕ in atTop,
      prob (actualRankLaw (T n)) (fun rank => actualRankGate (T n) (lowerCommonSteps n) (g n) (base n) rank &&
        !actualRankGate (T n) (lowerCommonSteps n) (g n) (sharedEnhancedGuard n (base n)) rank) ≤
      (n:ℝ)^(-A) := by
  have hLog := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)).eventually_ge_atTop (max 5 (A+3))
  have hSmall := (log_nat_pow_div_rpow_zero 1 hu).eventually_lt_const (show (0:ℝ)<1/64 by norm_num)
  have hPow := ((tendsto_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)).eventually_ge_atTop (3:ℝ)
  filter_upwards [hBase,hδ,hLog,hSmall,hPow ,eventually_ge_atTop (12:ℕ)]
    with n hb hdel hln hsm hpow hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hN : (12:ℝ) ≤ n := by exact_mod_cast hn
  change max (5:ℝ) (A+3) ≤ Real.log (n:ℝ) at hln
  have hln₅ : (5:ℝ) ≤ Real.log (n:ℝ) := (le_max_left _ _).trans hln
  change (3:ℝ) ≤ (n:ℝ)^((1:ℝ)/2) at hpow
  have hη0 := sharedCutEta_lower_admissible.1.le
  have hη1 : sharedCutEta ≤ 1/2 := by norm_num [sharedCutEta]
  obtain ⟨hM,_,hLG⟩ := integer_cut_log_and_edges hη0 hη1 hn
  have hm : 3 ≤ lowerCommonM₀ n-3*(lowerCommonSteps n:ℝ) := hpow.trans hM
  have hm₀ : 0 < lowerCommonM₀ n := by linarith [Nat.cast_nonneg (α:=ℝ) (lowerCommonSteps n)]
  have hτ : Real.log ((Finset.range n).card:ℝ) ≤ (Real.log (n:ℝ))^2 := by
    rw [Finset.card_range]
    nlinarith only [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ Real.log n by linarith)
      (Real.log_nonneg hn1)]
  have hlog0 : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg hn1
  have hLG' : Real.log (lowerCommonM₀ n)-Real.log (lowerCommonM₀ n-3*(lowerCommonSteps n:ℝ)) ≤
      Real.log (n:ℝ) := hLG.trans (by linarith)
  have hh : δ n*Real.log (n:ℝ) ≤ ((Real.log (n:ℝ))^1)/((n:ℝ)^u) := by
    have hx := mul_le_mul_of_nonneg_right hdel.2 hlog0
    rw [Real.rpow_neg hn0.le] at hx
    rw [pow_one,div_eq_mul_inv]
    exact hx.trans_eq (mul_comm _ _)
  have hd2 : δ n ≤ 1/2 := by
    have h := hdel.1
    nlinarith only [hh.trans hsm.le,mul_le_mul_of_nonneg_left hln₅ h]
  have hgδ : δ n*(Real.log (lowerCommonM₀ n) -
      Real.log (lowerCommonM₀ n-3*(lowerCommonSteps n:ℝ))) ≤ 1/64 :=
    (mul_le_mul_of_nonneg_left hLG' hdel.1).trans (hh.trans hsm.le)
  have hStep : ((lowerCommonSteps n:ℝ)+1)*(n:ℝ) ≤ (n:ℝ)^3 := by
    have hMass : lowerCommonM₀ n = (n:ℝ)*((n:ℝ)-1)/2 := lowerCommonM₀_matches_completeMass n
    have h := ((show (lowerCommonSteps n:ℝ)+1 ≤ (n:ℝ)^2 by nlinarith only [hm,hMass,sq_nonneg (n:ℝ),hn0.le]))
    nlinarith only [mul_le_mul_of_nonneg_right h hn0.le]
  have hGood (i : ℕ) (G : Graph) (h : base n i G) (_ : i < lowerCommonSteps n) :
      G.Nodup ∧ (G.toFinset.card:ℝ)=lowerCommonM₀ n-3*(i:ℝ) ∧
      ∃ D > 0, ∀ e ∈ G, (1-δ n)*D ≤ ((trackingWedges (T n) G e).card:ℝ) ∧
        ((trackingWedges (T n) G e).card:ℝ) ≤ (1+δ n)*D := by
    obtain ⟨hi,hN,hC,_,_,hRow⟩ := hb.point i G h
    have hv : (i:ℝ) ≤ (lowerCommonSteps n:ℝ) := by exact_mod_cast hi
    have hd : 0 < (lowerCommonM₀ n-3*(i:ℝ))/lowerCommonM₀ n := div_pos (by linarith) hm₀
    exact ⟨hN,hC,_,by positivity,hRow⟩
  have h := actual_rank_induced_gate_slack_cost (T n) (Finset.range n) (lowerCommonSteps n)
    (g n) hb.startNodup (base n) (lowerCommonM₀ n) (δ n) ((Real.log (n:ℝ))^2)
    (by simpa only [Finset.card_range] using (show 1 ≤ n by omega)) hτ hm₀ hm hdel.1 hd2 hgδ hGood
  have hLoss : prob (actualRankLaw (T n)) (fun rank =>
      actualRankGate (T n) (lowerCommonSteps n) (g n) (base n) rank &&
        !actualRankGate (T n) (lowerCommonSteps n) (g n) (sharedEnhancedGuard n (base n)) rank) ≤
      ((lowerCommonSteps n:ℝ)+1)*n*Real.exp (-4*(Real.log (n:ℝ))^2) := by
    have hguard : sharedEnhancedGuard n (base n) =
        (fun i G => base n i G ∧
          ¬badInducedSetWithSlack (Finset.range n) (lowerCommonSteps n) (lowerCommonM₀ n)
            ((Real.log (n : ℝ)) ^ 2) i G) := by
      funext i G
      rfl
    rw [hguard]
    simpa only [Finset.card_range] using h
  refine hLoss.trans ((mul_le_mul_of_nonneg_right hStep (Real.exp_nonneg _)).trans ?_)
  let q := Real.log (n:ℝ)
  have hq : 0 ≤ q := hlog0
  have hQ : A+3 ≤ q := (le_max_right _ _).trans hln
  have hUp := mul_le_mul_of_nonneg_right hQ hq
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn0,Real.rpow_def_of_pos hn0,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  norm_num only [Nat.cast_ofNat]
  change q*(3:ℝ) + (-4)*q^2 ≤ q*(-A)
  nlinarith only [hUp,sq_nonneg q]


end
end JSP960.TrueFourCycle
