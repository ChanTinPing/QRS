module

public import ZigzagLowMomentCutoff
@[expose] public section

/-! The loss of lower single mass under an actual growing cutoff
is negligible in the product-graph window. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue

theorem lowSingleGraphMass_pos {x k b : ℕ} (P : Finset (Block x)) (v : ℝ) :
    0 < lowSingleGraphMass (k:=k) (b:=b) P v := by
  rw [← lowMarkedTerm_mean]
  let empty : Graph x := ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  let W (G : Graph x) := (lowMarkedTerm (b:=b) (k:=k) P v).weight (fun U => inside U.val) G
  have term : 0 < W empty := by
    unfold W empty MarkedTerm.weight fieldTerm Zigzag.miss tagPenalty
    simp only [disjoint_empty_left,ite_true,one_mul]
    positivity
  have s := term.trans_le (single_le_sum (f:=W) (fun G _ => MarkedTerm.weight_nonneg ..) (mem_univ empty))
  change 0 < finiteMean W
  exact div_pos s (by positivity)

set_option maxHeartbeats 900000 in
theorem lowTruncation_window {x k b : ℕ → ℕ} {a ζ ε : ℝ} {H : ℕ → ℝ}
    (h : Peak x b a) (hk : OrderAt x (fun i => (k i:ℝ)) 1)
    (ha : 3/2 < a) (hH : OrderAt x H ζ) (zp : 0 < ζ) (ζS : 2-a < ζ) (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ P : Finset (Block (x i)), (P : Set (Block (x i))).PairwiseDisjoint id →
      (∀ D ∈ P, D.card ≤ b i) → (topBlocks P (b i)).card = k i →
      let W (G : Graph (x i)) := (lowMarkedTerm (b:=b i) (k:=k i) P 1).weight (fun U => inside U.val) G
      (finiteMean W-finiteMean (fun G => if W G ≤ exp (H i) then W G else 0))/finiteMean W ≤ ε := by
  let F i := H i/2
  let B i := 2+2*(b i:ℝ)^2+topPoissonMean (x i) (k i) (b i)/2
  let W (c : ℝ) (p : 0 < c) := OrderAt.fixed h.large p
  have hS : OrderAt x (fun i => topPoissonMean (x i) (k i) (b i)) (2-a) := by
    have e := (hk.nat 2).div h.amount
    norm_num at e
    exact e.cong (Eventually.of_forall fun i => (topPoissonMean_expected (x i) (k i) (b i)).symm)
  have hF : OrderAt x F ζ := by simpa only [F,sub_zero] using hH.div (W 2 (by norm_num))
  have hB : OrderAt x B (max 0 (2-a)) := by
    simpa only [B,mul_zero,zero_add,max_self,sub_zero] using
      (((W 2 (by norm_num)).add ((W 2 (by norm_num)).mul (h.small.nat 2)) h.large).add
        (hS.div (W 2 (by norm_num))) h.large)
  have room := hB.smaller hF h.large (max_lt zp ζS)
  have expzero : Tendsto (fun i => exp (-(F i))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_one_mul] using tendsto_exp_atBot.comp
      ((tendsto_order_positive hF h.large zp).const_mul_atTop_of_neg (by norm_num : (-1:ℝ)<0))
  filter_upwards [lowSingleGraphMass_window h hk ha (show (0:ℝ)<1 by norm_num) zero_lt_one,
    lowSingleGraphMass_window h hk ha (show (0:ℝ)<2 by norm_num) zero_lt_one,
    peak_geometry h,room,expzero.eventually (gt_mem_nhds ep)] with i H₁ H₂ geo r e P pd pc top
  intro W
  let M₁ := lowSingleGraphMass (k:=k i) (b:=b i) P 1
  let M₂ := lowSingleGraphMass (k:=k i) (b:=b i) P 2
  let f := (internal P).card
  let N := ((ER.pairs (x i)).card:ℝ)
  let S := topPoissonMean (x i) (k i) (b i)
  have h₁ := (abs_le.mp (H₁ P pd pc top)).1
  have h₂ := (abs_le.mp (H₂ P pd pc top)).2
  change -(1:ℝ) ≤ log M₁-lowSingleLeading (x i) (k i) (b i) f 1 at h₁
  change log M₂-lowSingleLeading (x i) (k i) (b i) f 2 ≤ 1 at h₂
  norm_num [lowSingleLeading] at h₁ h₂
  have p₁ : 0 < M₁ := lowSingleGraphMass_pos _ _
  have p₂ : 0 < M₂ := lowSingleGraphMass_pos _ _
  have xp : 0 < (x i:ℝ) := by exact_mod_cast geo.1
  have n : (x i:ℝ)^2/4 ≤ N := pair_count_lower (by omega)
  have np : 0 < N := (by positivity : 0 < (x i:ℝ)^2/4).trans_le n
  have fge : (f:ℝ) ≤ (x i:ℝ)*b i := internal_card_bound pd pc
  have b : (f:ℝ)^2/N ≤ 4*(b i:ℝ)^2 := by
    calc
      _ ≤ ((x i:ℝ)*b i)^2/N := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) fge 2) np.le
      _ ≤ ((x i:ℝ)*b i)^2/((x i:ℝ)^2/4) := div_le_div_of_nonneg_left (by positivity) (by positivity) n
      _ = _ := by field_simp
  have m : M₂/M₁ ≤ exp (B i) := by
    apply (log_le_iff_le_exp (div_pos p₂ p₁)).mp
    rw [log_div p₂.ne' p₁.ne']
    unfold B
    linarith only [h₁,h₂,b]
  have mass : finiteMean W = M₁ := lowMarkedTerm_mean P 1
  have square : finiteMean (fun G => (W G)^2) = M₂ := by
    unfold W
    simp_rw [lowMarkedTerm_square,lowMarkedTerm_mean]
    rfl
  have loss := cutoffMean_loss W (fun G => MarkedTerm.weight_nonneg ..) (H i)
  rw [square,mass] at loss
  rw [mass]
  refine (div_le_div_of_nonneg_right loss p₁.le).trans ?_
  rw [mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left m (exp_pos _).le).trans ?_
  rw [← exp_add]
  refine (exp_le_exp.mpr ?_).trans e.le
  unfold F at r ⊢
  linarith

end Response.Zigzag.Replica.FibreRepair
