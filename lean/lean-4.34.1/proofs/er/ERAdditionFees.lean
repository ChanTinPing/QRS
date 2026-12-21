module

public import ERReserveCost
public import ERGraphSize
@[expose] public section

/-! Charges for the random pin, the two guard failures and clipping
in one addition. Every estimate is uniform over late rows and depths. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

variable {d : ℝ} {i l n t : ℕ}

theorem addition_clip_le (hi : 1 ≤ clipScale i) :
    Real.sqrt (clipScale i) ≤ clipScale i := by
  nlinarith only [hi,Real.sq_sqrt (by linarith : 0 ≤ clipScale i)]

theorem addition_rapid (j : ℕ) :
    Tendsto (fun i => (host i:ℝ)^j * Real.exp (-Real.sqrt (clipScale i))) atTop (𝓝 0) := by
  have eq (i : ℕ) : Real.sqrt (clipScale i) ^ 40 = (host i:ℝ) := by
    rw [show 40 = 2*20 by decide,pow_mul,Real.sq_sqrt (by unfold clipScale; positivity),clip_pow]
  simpa only [Function.comp_def,pow_mul,eq] using
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (40*j)).comp
      (Real.tendsto_sqrt_atTop.comp clip_top)

theorem addition_pin (lo : start (B l) (earlyPairs l i) ≤ n) (ht : t < depths i)
    (hi : 1 ≤ clipScale i) :
    (t:ℝ)*(((2*B l:ℕ):ℝ)*(2*Real.sqrt (clipScale i))/
        (Fintype.card (Slots ((n+1)*B l)):ℝ)) ≤
      (2*((2*B l:ℕ):ℝ))*(clipScale i)⁻¹ := by
  have hc : 0 < clipScale i := by linarith
  have hcard : clipScale i ^ 19 ≤ (Fintype.card (Slots ((n+1)*B l)):ℝ) := by
    refine (prefix_lower lo).trans (Nat.cast_le.mpr ?_)
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.add_mul,one_mul]
    omega
  have hD : 0 < (Fintype.card (Slots ((n+1)*B l)):ℝ) :=
    lt_of_lt_of_le (by positivity) hcard
  have ht' : (t:ℝ) ≤ clipScale i ^ 10 := by
    refine (Nat.cast_le.mpr ht.le).trans ?_
    rw [clipScale,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
    exact Nat.floor_le (by positivity)
  rw [← mul_div_assoc,← div_eq_mul_inv,div_le_div_iff₀ hD hc]
  calc
    _ ≤ clipScale i ^ 10 * (((2*B l:ℕ):ℝ)*(2*clipScale i)) * clipScale i := by
      have := addition_clip_le hi
      gcongr
    _ = 2*((2*B l:ℕ):ℝ)*clipScale i ^ 12 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ hi (by decide : 12 ≤ 19)).trans hcard) (by positivity)

theorem addition_bad {u v : ℕ} (A : Type) [Fintype A]
    (small : exposure A l u v (radius i) ≤ lossTail A i)
    (count : (Fintype.card (Digits l A n t):ℝ) ≤ 10*(host i:ℝ)^4)
    (one : 1 ≤ clipScale i) :
    exposure A l u v (radius i) *
      (Fintype.card (Digits l A n t)*Real.sqrt (clipScale i)) ≤
      10*((host i:ℝ)^5 * lossTail A i) := by
  have low : 0 ≤ lossTail A i := by unfold lossTail; positivity
  have h := (addition_clip_le one).trans ((le_self_pow₀ one (by decide)).trans_eq (clip_pow i))
  refine le_trans (b:=lossTail A i * (10*(host i:ℝ)^4 * host i)) ?_ (by ring_nf; exact le_rfl)
  gcongr

variable (hd : 0 < d)
include hd in
theorem addition_fees (l : ℕ) (A : Type) [Fintype A] (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ n : ℕ, start (B l) (earlyPairs l i) ≤ n → n < N d l i →
      ∀ t ∈ range (depths i),
      (t:ℝ)*(((2*B l:ℕ):ℝ)*(2*Real.sqrt (clipScale i))/
        (Fintype.card (Slots ((n+1)*B l)):ℝ)) ≤ ε ∧
      exposure A l n (n*B l-hiddenPairs l i-B l) (radius i) *
        (Fintype.card (Digits l A (n+1) t)*Real.sqrt (clipScale i)) ≤ ε ∧
      exposure A l (n+1) ((n+1)*B l-hiddenPairs l i) (radius i) *
        (Fintype.card (Digits l A (n+1) t)*Real.sqrt (clipScale i)) ≤ ε ∧
      (Fintype.card (Digits l A (n+1) t):ℝ)*Real.exp (-Real.sqrt (clipScale i)) ≤ ε := by
  have pin := (tendsto_inv_atTop_zero.comp clip_top).const_mul (2*((2*B l:ℕ):ℝ))
  have rare := (loss_rapid A 5).const_mul 10
  have clip := (addition_rapid 4).const_mul 10
  rw [mul_zero] at pin rare clip
  filter_upwards [clip_top.eventually (eventually_ge_atTop (1:ℝ)),
    exposure_uniform hd A l,digit_bound hd l A,pin.eventually (gt_mem_nhds he),
    rare.eventually (gt_mem_nhds he),clip.eventually (gt_mem_nhds he)]
    with i one fall size hpin hrare hclip
  intro n lo hi t mem
  have ht := mem_range.mp mem
  have hc := size (n+1) t hi ht
  have hn : 0 < n := lt_of_lt_of_le (by unfold start; positivity) lo
  have h₀ := suffix_size lo
  have h₁ : hiddenPairs l i < (n+1)*B l := by rw [Nat.add_mul,one_mul]; omega
  have p := fall n _ hi.le (le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)) hn (Nat.sub_pos_of_lt h₀)
  have q := fall (n+1) _ hi (Nat.sub_le _ _) (Nat.succ_pos n) (Nat.sub_pos_of_lt h₁)
  refine ⟨(addition_pin lo ht one).trans (le_of_lt hpin),
    (addition_bad A p hc one).trans (le_of_lt hrare),
    (addition_bad A q hc one).trans (le_of_lt hrare),?_⟩
  refine (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans ?_
  rw [mul_assoc]
  exact le_of_lt hclip

#print axioms addition_fees
end Response.ERLower.Macro
