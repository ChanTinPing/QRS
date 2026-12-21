module

public import ZigzagPosMomRates
@[expose] public section

/-! The normalized total of all charged cells with few large-cell
vertices, without any restriction on local edge or top counts. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

variable {n : ℕ}

def sparseSide (V : Block n) (P Q : Finset (Block n)) (b L : ℕ) (τ : Equiv.Perm V) :=
  cellOccupancy ((crossCells V P Q τ).filter
    (fun c => 4*b < 5*(cellVertices c).card)) ≤ L

theorem localScore_nn (P : Finset (Block n)) (V : Block n) (x f k b : ℕ) :
    0 ≤ localScore P V b (localT x f) (topTilt x k b) := by
  have := localT_nonneg x f
  have := localTilt_nonneg x k b
  unfold localScore
  positivity

set_option maxHeartbeats 1200000 in
theorem cross_row_window {x k b : ℕ → ℕ} {a ε : ℝ}
    (h : Peak x b a) (hk : OrderAt x (fun i => (k i:ℝ)) 1) (ha : 3/2 < a) (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ n (V : Block n) (P Q : Finset (Block n)) (f L : ℕ),
      V.card = x i → 4*b i*L ≤ x i →
      (∀ D ∈ Q, D ⊆ V) → (∀ D ∈ P, D.card ≤ b i) → (∀ D ∈ Q, D.card ≤ b i) →
      (P : Set (Block n)).PairwiseDisjoint id → (Q : Set (Block n)).PairwiseDisjoint id →
      (topBlocks P (b i)).card = k i → (topBlocks Q (b i)).card = k i →
      (internal P).card = f → (internal Q).card = f → (f:ℝ) ≤ (x i:ℝ)*b i →
      ∀ (Ω : Finset (Equiv.Perm V)), (∀ τ ∈ Ω, sparseSide V P Q (b i) L τ) →
      (∑ τ ∈ Ω, crossKernel P (Slots.rename τ.symm Q) (b i)
        (localT (x i) f) (topTilt (x i) (k i) (b i))) ≤
        exp (localScore P V (b i) (localT (x i) f) (topTilt (x i) (k i) (b i))+ε)*(x i).factorial := by
  obtain ⟨ζ,ζlo,ζhi⟩ := exists_between (show max 0 (2-a) < (1/2:ℝ) from max_lt (by norm_num) (by linarith))
  have zp : 0 < ζ := (le_max_left ..).trans_lt ζlo
  have ζh : 2-a < ζ := (le_max_right ..).trans_lt ζlo
  let K i := ⌊(x i:ℝ)^ζ⌋₊
  let X := OrderAt.base h.large
  let W (c : ℝ) (p : 0 < c) := OrderAt.fixed h.large p
  have hK : OrderAt x (fun i => (K i:ℝ)) ζ := by
    have o := X.power ζ
    rw [mul_one] at o
    exact o.round_down zp h.large
  let C i := 8*(b i:ℝ)^2
  have hC : OrderAt x C 0 := by
    simpa only [C,mul_zero,zero_add] using (W 8 (by norm_num)).mul (h.small.nat 2)
  let F i := (K i:ℝ)/(2*(b i:ℝ))
  have hF : OrderAt x F ζ := by
    simpa only [F,zero_add,sub_zero] using hK.div ((W 2 (by norm_num)).mul h.small)
  have ez : Tendsto (fun i => exp (-F i)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_one_mul] using tendsto_exp_atBot.comp
      ((tendsto_order_positive hF h.large zp).const_mul_atTop_of_neg (by norm_num : (-1:ℝ)<0))
  have e : 0 < exp ε-exp (ε/2) := sub_pos.mpr (exp_lt_exp.mpr (by linarith))
  have pl := cross_row_rates h hk hK ha ζhi (show 0 < ε/2 by positivity)
  have tail := crossResidue_lowPlacement_large_window h hk hK hC (by linarith) zp ζh zp
  filter_upwards [peak_geometry h,pl,tail,ez.eventually (gt_mem_nhds e)] with
    i geo pl tail tiny n V P Q f L vx lm qv pc qc pd qd pk qk pf qf hf Ω near
  let β := topTilt (x i) (k i) (b i)
  let T := localT (x i) f
  let S := localScore P V (b i) T β
  let R (σ : Equiv.Perm V) := crossKernel P (Slots.rename σ.symm Q) (b i) T β
  let Ω₁ := Ω.filter (fun σ => cellOccupancy (crossCells V P Q σ) ≤ K i)
  let Ω₂ := Ω.filter (fun σ => ¬cellOccupancy (crossCells V P Q σ) ≤ K i)
  have small := cross_row_small vx qv pd qd pc qc pk qk qf (by omega) geo.2.2.1 hf pl.1 pl.2.1 Ω₁
    (fun σ hσ => (mem_filter.mp hσ).2)
  have high := tail n V P Q L vx lm qv pc qc pd qd Ω₂
    (fun σ hσ => (Nat.lt_of_not_ge (mem_filter.mp hσ).2).le)
    (fun σ hσ => near σ (mem_filter.mp hσ).1)
  rw [vx,neg_div,div_le_iff₀ (by positivity)] at high
  have xp : 0 < (x i:ℝ) := by exact_mod_cast geo.1
  have bound (σ : Equiv.Perm V) :
      2*T*(internal P ∩ internal (Slots.rename σ.symm Q)).card ≤ C i := by
    have g : ((internal P ∩ internal (Slots.rename σ.symm Q)).card:ℝ) ≤ f :=
      Nat.cast_le.mpr ((card_le_card inter_subset_left).trans_eq pf)
    have u := mul_le_mul (mul_le_mul_of_nonneg_left (localT_le (by omega) hf)
      (by norm_num : (0:ℝ) ≤ 2)) (g.trans hf) (by positivity) (by positivity)
    refine u.trans_eq ?_
    unfold C
    field_simp
    ring
  have later : (∑ σ ∈ Ω₂, R σ) ≤ exp (-F i)*(x i).factorial := by
    refine le_trans ?_ high
    rw [mul_sum]
    refine sum_le_sum fun σ _ => ?_
    unfold R crossKernel
    rw [topBlocks_rename,topMatches_eq_inter_rename]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (bound σ)) (by positivity)
  have base : 0 ≤ S := localScore_nn P V _ _ _ _
  change (∑ σ ∈ Ω, R σ) ≤ exp (S+ε)*(x i).factorial
  have split : (∑ σ ∈ Ω₁, R σ)+(∑ σ ∈ Ω₂, R σ) = ∑ σ ∈ Ω, R σ := sum_filter_add_sum_filter_not _ _ _
  rw [← split]
  refine (add_le_add small later).trans ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  change exp (S+_) + exp (-F i) ≤ exp (S+ε)
  rw [exp_add,exp_add]
  have m := mul_le_mul_of_nonneg_left (exp_le_exp.mpr pl.2.2) (exp_pos S).le
  linarith only [m,tiny,mul_le_mul_of_nonneg_right (one_le_exp_iff.mpr base) e.le]

#print axioms cross_row_window

end Response.Zigzag.Replica.FibreRepair
