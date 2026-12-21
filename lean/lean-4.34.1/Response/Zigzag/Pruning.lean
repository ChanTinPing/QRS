module

public import Response.Zigzag.MixedWindow
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Large
variable {u b s : ℕ → ℕ} {δ p : ℝ}

theorem cutoff (h : Peak u b p) (hd : 0 < δ) :
    covers u b (fun i => ⌊δ * u i / b i⌋₊) δ := by
  have he := h.little
  have hx : Tendsto (fun i => δ * (u i:ℝ)/b i) atTop atTop := by
    have h0 : Tendsto (fun i => (b i:ℝ)/u i) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨he,(h.small.div (OrderAt.base h.large)).pos⟩
    have hh := (tendsto_inv_nhdsGT_zero.comp h0).const_mul_atTop hd
    simpa only [Function.comp_def,inv_div,mul_div_assoc] using hh
  have hh := (tendsto_nat_floor_div_atTop.comp hx).mul_const δ
  rw [one_mul] at hh
  apply hh.congr'
  filter_upwards [h.small.pos,(OrderAt.base h.large).pos] with i hi hj
  simp only [Function.comp_apply]
  field_simp



theorem negative (h : Peak u b p) (hd : 0 < δ) :
    Tendsto (fun i => slope (u i) (b i) ⌊δ*u i/b i⌋₊ / log (u i))
      atTop (𝓝 (p-1-δ/log 2)) := by
  have hh := (((OrderAt.fixed h.large hd).mul (OrderAt.base h.large)).div h.small)
  norm_num at hh
  have he := h.amount.rate.sub (hh.round_down zero_lt_one h.large).rate
  have hi := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (large_log.comp h.large)
  have ht := (he.add hi).sub ((h.size.mul ((cutoff h hd).sub h.little)).div_const 2)
  rw [show p-1 + 0 - (2/log 2 * (δ-0))/2 = p-1-δ/log 2 by ring] at ht
  apply ht.congr
  intro i
  simp only [Function.comp_apply,slope]
  ring

theorem rare (h : Peak u b p) (hd : 0 < δ) (hp : (p-1)*log 2 < δ) :
    Tendsto (fun i => fraction (accident (u i) (b i) ⌊δ*u i/b i⌋₊)) atTop (𝓝 0) := by
  have hh := (((OrderAt.fixed h.large hd).mul (OrderAt.base h.large)).div h.small)
  norm_num at hh
  have he := (hh.round_down zero_lt_one h.large).grows h.large zero_lt_one
  have hv := (negative h hd).neg_mul_atTop (sub_neg.mpr ((lt_div_iff₀ base_pos).mpr hp))
    (large_log.comp h.large)
  have hz : Tendsto (fun i => slope (u i) (b i) ⌊δ * u i / b i⌋₊) atTop atBot := by
    apply hv.congr'
    filter_upwards [(large_log.comp h.large).eventually (eventually_gt_atTop 0)] with i hi
    exact div_mul_cancel₀ _ hi.ne'
  have hu := Real.tendsto_exp_atBot.comp (he.atTop_mul_atBot₀ hz)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun _ => fraction_nonneg _
  filter_upwards [h.lt,h.big.eventually (eventually_gt_atTop 0),
    he.eventually (eventually_ge_atTop 1)] with i hi hb hi'
  exact packing_bound (Nat.zero_lt_of_lt hi) (by exact_mod_cast hb) hi.le (by exact_mod_cast hi')

theorem broad (h : Peak u b p) (hp : p ≤ 4/3) :
    Tendsto (fun i => fraction (accident (u i) (b i) ⌊(0.24:ℝ)*u i/b i⌋₊)) atTop (𝓝 0) := by
  apply rare h (by norm_num)
  nlinarith [Real.log_two_lt_d9,base_pos]

theorem narrow (h : Peak u b p) (hp : p ≤ 1.07) :
    Tendsto (fun i => fraction (accident (u i) (b i) ⌊(0.05:ℝ)*u i/b i⌋₊)) atTop (𝓝 0) := by
  apply rare h (by norm_num)
  nlinarith [Real.log_two_lt_d9,base_pos]

end Large

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Large
open Tilt
variable {n b m t q : ℕ} {K : ℝ}

theorem residual_ceiling (hn : 0 < n) (hb : 1 ≤ b) (ht : 2*t*(b+1)*b ≤ n) :
    ceiling (remnant n b t) b ≤ 2*ceiling n b := by
  let x := remnant n b t
  have hh : 2*t*(b+1) ≤ n := by nlinarith
  have hp : 0 < x := by unfold x remnant;apply Nat.sub_pos_of_lt;nlinarith
  have ha : (x:ℝ) = n - t*(b+1:ℝ) := by
    unfold x remnant;rw [Nat.cast_sub (by nlinarith : t*(b+1) ≤ n)];push_cast;rfl
  have he : 2*(t:ℝ)*(b+1)*b ≤ n := by exact_mod_cast ht
  have hl : 2*(t:ℝ)*(b+1) ≤ n := by exact_mod_cast hh
  have hc : -2 ≤ -(t*(b+1:ℝ)/n) := by field_simp;linarith
  have hu := one_add_mul_le_pow hc b
  rw [show 1 + -(t*(b+1:ℝ)/n) = (x:ℝ)/n by rw [ha];field_simp;ring,
    div_pow,le_div_iff₀ (by positivity)] at hu
  have hd : 1/2 ≤ 1+b*(-(t*(b+1:ℝ)/n)) := by field_simp;linarith
  have hx : (n:ℝ)^b ≤ 2*(x:ℝ)^b := by
    linarith [mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (n:ℝ)^b)]
  have hs : (x:ℝ) ≤ n := by exact_mod_cast Nat.sub_le _ _
  have hx' := mul_le_mul hs hx (by positivity) (by positivity)
  have := d_pos b
  change ceiling x b ≤ _
  unfold ceiling
  field_simp
  nlinarith

theorem larger (h : Tilt.narrow n b K) (hn : 0 < n) (ht : 4*t*(b+1)*b ≤ n)
    (hf : fits n b (q+1)) :
    termWeight (remnant n b t) b (K-t) (q+1) ≤
      2*ceiling n b * termWeight (remnant n b t) b (K-t) q := by
  have hb := h.1.size
  have hx : 20*t*(b+1) ≤ n := by nlinarith
  have hr := residual h hx
  let x := remnant n b t
  have he : n ≤ 2*x := by unfold x remnant;rw [Nat.mul_sub];apply Nat.le_sub_of_add_le;nlinarith
  have hf' : 20*(q+1)*b ≤ 2*x := le_trans hf he
  have hf'' : 20*q*b ≤ 2*x := le_trans (fits_before hf) he
  have hj : J (K-t) (q+1) = J (K-t) q - 1 := by unfold J; push_cast; ring
  have hv : X x b (q+1) = X x b q - b := by unfold X;push_cast;ring
  obtain ⟨hp,_,h1,_,_⟩ := hr.room hf'
  have hu := (lt_div_iff₀ hp).mp h1
  rw [hj] at hp
  rw [hv,hj] at hu
  have hg : 2 ≤ gap b (yStar b (X x b q) (J (K-t) q)) := by
    rw [gap_eq (by omega) (stationary hr hf''),le_sub_comm,div_le_iff₀ (by linarith : 0 < J (K-t) q)]
    unfold X J
    have hh : (x:ℝ) ≤ (b-2:ℝ)*(K-t) := hr.high
    linarith [Nat.cast_nonneg (α := ℝ) q]
  have hs := stationary hr hf'
  change termWeight x _ _ _ ≤ 2*_*termWeight x _ _ _
  unfold termWeight
  generalize yStar b (X x b (q+1)) (J (K-t) (q+1)) = z at hs ⊢
  rw [hv,hj] at hs ⊢
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (residual_ceiling (t := 2*t) hn (by omega : 1 ≤ b) (by nlinarith)) (exp_pos _).le)
  apply upper_exp hb (by linarith) _ (by linarith) _ hs hg
  · have hh : 20 * (q+1:ℝ) * b ≤ n := by exact_mod_cast hf
    unfold X x remnant
    rw [Nat.cast_sub (by nlinarith : 2*t*(b+1) ≤ n),Nat.cast_sub (by nlinarith : t*(b+1) ≤ n)]
    push_cast
    linarith [show 0 ≤ (t:ℝ)*(b+1) by positivity]
  have h50 : 50 ≤ (b:ℝ) := by exact_mod_cast hb
  have hh : 20*(t:ℝ)*(b+1) ≤ n := by exact_mod_cast hx
  unfold J remnant
  rw [Nat.cast_sub (by nlinarith : 2*t*(b+1) ≤ n)]
  push_cast
  nlinarith [h.1.low,h.1.pos,Nat.cast_nonneg (α := ℝ) q]

theorem fixed_drop (h : Tilt.narrow n b K) (hn : 0 < n) (hm : 4*m*(b+1)*b ≤ n)
    (i : Label n b) (T : Finset (Label n b)) (U : Finset (Label n (b+1))) (hi : i ∉ T) :
    fixed K m U (insert i T) ≤ 2*ceiling n b * fixed K m U T := by
  by_cases hz : fixed K m U (insert i T) = 0
  · rw [hz];exact mul_nonneg (by have := ceiling_nn n b;positivity) (fixed_nn _ _)
  have ha := fixed_ok hz
  have ht := (Nat.mul_le_mul_right b (Nat.mul_le_mul_right (b+1)
    (Nat.mul_le_mul_left 4 ha.2.2.2.1))).trans hm
  have he : allowed m T U := by
    refine ⟨ha.1.sub (subset_insert _ _),?_,ha.2.2.1,ha.2.2.2.1,?_⟩
    · have hfit := ha.2.1
      rw [card_insert_of_notMem hi] at hfit
      exact fits_before hfit
    exact ha.2.2.2.2.mono_left (biUnion_subset_biUnion_of_subset_left _ (subset_insert _ _))
  rw [fixed,ite_eq_left ha,card_insert_of_notMem hi,fixed,ite_eq_left he]
  have hfit := ha.2.1
  rw [card_insert_of_notMem hi] at hfit
  exact larger h hn ht hfit
end Large

namespace Large
open Tilt
variable {n b m : ℕ} {K : ℝ}

theorem mix_drop (h : Tilt.narrow n b K) (hn : 0 < n) (hm : 4*m*(b+1)*b ≤ n)
    (G : Graph n) (i : Label n b) (A : Finset (Label n b)) (hi : i ∉ A) :
    value (mix b K m G) (insert i A) - value (mix b K m G) A ≤ 2*ceiling n b := by
  let _ : DecidableEq (Label n b) := fun _ _ => Classical.propDecidable _
  let w := mix b K m G
  have hp := mix_pack (b := b) (m := m) (K := K) G
  have hu : (∑ T ∈ A.powerset, w (insert i T)) ≤ 2*ceiling n b * partition w A := by
    rw [as_sum,mul_sum]
    apply sum_le_sum
    intro T hT
    unfold w mix
    rw [mul_sum]
    apply sum_le_sum
    intro U _
    convert fixed_drop h hn hm i T U (fun he => hi (mem_powerset.mp hT he)) using 1
    congr! 5
  have hh := add_one_le_exp (value w (insert i A) - value w A)
  suffices hh' : value w (insert i A) - value w A ≤ 2*ceiling n b by
    convert hh' using 1
    congr! 7
  rw [hp.ratio,le_div_iff₀ (hp.positive _),add_term _ hi] at hh
  apply le_of_mul_le_mul_right _ (hp.positive A)
  unfold w at *
  linarith

end Large

namespace Large
open Tilt
variable {n b m : ℕ} {K : ℝ}

theorem prune_bound (h : Tilt.narrow n b K) (hn : 0 < n) (hm : 4*m*(b+1)*b ≤ n)
    (G : Graph n) (A R : Finset (Label n b)) :
    value (mix b K m G) (R ∪ A) - value (mix b K m G) A ≤ R.card*(2*ceiling n b) := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert i R hi ih =>
    rw [insert_union,card_insert_of_notMem hi,Nat.cast_succ]
    by_cases hx : i ∈ R ∪ A
    · rw [insert_eq_of_mem hx]
      linarith [ceiling_nn n b]
    linarith [mix_drop h hn hm G i (R ∪ A) hx]

def close_pairs (G : Graph n) (b : ℕ) :=
  ∑ i ∈ seen G b, ((seen G b ∩ slice i (b-1)).card:ℝ)

def robust (G : Graph n) (b : ℕ) :=
  (seen G b).filter (fun i => seen G b ∩ slice i (b-1) = ∅)

theorem prune (h : Tilt.narrow n b K) (hn : 0 < n) (hm : 4*m*(b+1)*b ≤ n) (G : Graph n) :
    mixed b m K G - value (mix b K m G) (robust G b) ≤ close_pairs G b * (2*ceiling n b) := by
  have he : (((seen G b \ robust G b).card):ℝ) ≤ close_pairs G b := by
    have hh : seen G b \ robust G b = (seen G b).filter
        (fun i => seen G b ∩ slice i (b-1) ≠ ∅) := by ext; simp [robust];tauto
    rw [hh,← sum_boole]
    apply sum_le_sum
    intro i hi
    split
    · rename_i h
      exact_mod_cast (card_pos.mpr (Finset.ne_empty_iff_nonempty.mp h))
    exact Nat.cast_nonneg _
  have hh := prune_bound h hn hm G (robust G b) (seen G b \ robust G b)
  rw [sdiff_union_of_subset (show robust G b ⊆ seen G b from filter_subset _ _)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right he (by have := ceiling_nn n b;positivity))
end Large

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Large
variable {n b : ℕ}

theorem close_expand (G : Graph n) :
    close_pairs G b = ∑ i : Label n b, ∑ j ∈ slice i (b-1),
      miss (inside i.val) G * miss (inside j.val) G := by
  have he (i : Label n b) :
      ∑ j ∈ slice i (b-1), miss (inside j.val) G =
      ((seen G b ∩ slice i (b-1)).card:ℝ) := by
    unfold miss
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    congr 2
    ext j
    simp [seen,cand,labels,family,and_comm]
  simp_rw [← mul_sum,he]
  have hx : seen G b = univ.filter (fun i : Label n b => Disjoint G.val (inside i.val)) := rfl
  unfold close_pairs
  conv_lhs => arg 1; rw [hx]
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  unfold miss
  split <;> simp

theorem close_mean (hb : 1 ≤ b) :
    (∑ G : Graph n, close_pairs G b) ≤ Fintype.card (Graph n) * (expected n b * tip n b) := by
  let D := (2:ℝ)^(b.choose 2)
  have he (i : Label n b) :
      D^2 * (∑ j ∈ slice i (b-1), ∑ G : Graph n, miss (inside i.val) G * miss (inside j.val) G) ≤
      Fintype.card (Graph n) * (tip n b * D) := by
    rw [mul_sum]
    simp_rw [show D = (2:ℝ)^(b.choose 2) from rfl, joint]
    have hu (j) (hj : j ∈ slice i (b-1)) :
        (i.val ∩ j.val).card = b-1 := (mem_filter.mp hj).2
    simp_rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hx := tip_bound i (Nat.sub_le b 1) (by omega)
    rw [show b-(b-1) = 1 by omega,pow_one] at hx
    apply le_trans _ hx
    rw [← nsmul_eq_mul,← sum_const]
    exact le_of_eq (sum_congr rfl fun j hj => by rw [hu j hj])
  simp_rw [close_expand]
  rw [sum_comm]
  have ht := sum_le_sum (s := univ) (fun i _ => he i)
  rw [← mul_sum,sum_const,card_univ,nsmul_eq_mul,size] at ht
  apply le_of_mul_le_mul_left _ (show 0 < D^2 by unfold D;positivity)
  simp_rw [sum_comm (s := (univ : Finset (Graph n)))]
  apply ht.trans_eq
  unfold expected D
  field_simp
end Large

namespace Large
open Tilt
variable {n b m : ℕ}

def expunge (n b m : ℕ) (W : ℝ) :=
  univ.filter (fun G : Graph n => ∃ K, Tilt.narrow n b K ∧
    W ≤ mixed b m K G - value (mix b K m G) (robust G b))

theorem expunge_bound (hn : 0 < n) (hb : 1 ≤ b) (hm : 4*m*(b+1)*b ≤ n)
    {W : ℝ} (hw : 0 < W) : fraction (expunge n b m W) ≤
      expected n b * tip n b * (2*ceiling n b) / W := by
  have hc : 0 ≤ 2*ceiling n b := by have := ceiling_nn n b;positivity
  have hh : ((expunge n b m W).card:ℝ)*W ≤
      (∑ G : Graph n, close_pairs G b)*(2*ceiling n b) := by
    rw [← nsmul_eq_mul,← sum_const,sum_mul]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (expunge n b m W))
      (fun G _ _ => mul_nonneg (sum_nonneg fun _ _ => by positivity) hc))
    apply sum_le_sum
    intro G hG
    obtain ⟨K,hk,he⟩ := (mem_filter.mp hG).2
    exact he.trans (prune hk hn hm G)
  rw [fraction,div_le_div_iff₀ (by positivity) hw]
  exact hh.trans ((mul_le_mul_of_nonneg_right (close_mean hb) hc).trans_eq (by ring))

end Large

namespace Large

theorem tax_precise : tax < 0.15 := by
  have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.0519/16+1) (add_one_le_exp (0.0519/16)) 16
  rw [← exp_natCast_mul] at ht
  have hh : log (20/19) ≤ (16:ℕ)*(0.0519/16:ℝ) := by
    apply (log_le_iff_le_exp (by norm_num)).mpr
    exact le_trans (by norm_num) ht
  unfold tax
  rw [div_mul_eq_mul_div,div_lt_iff₀ base_pos]
  push_cast at hh
  linarith [Real.log_two_gt_d9]

variable {u b m : ℕ → ℕ} {a q : ℝ} {w : ℕ → ℝ} (h : Peak u b a)

include h
theorem room (hm : ∀ᶠ i in atTop, (m i)^2 ≤ u i) :
    ∀ᶠ i in atTop, 4*m i*(b i+1)*b i ≤ u i := by
  have hh := ((((OrderAt.fixed h.large (by norm_num : (0:ℝ)<4)).mul
    (h.small.add (OrderAt.fixed h.large zero_lt_one) h.large)).mul h.small).nat 2).smaller
      (OrderAt.base h.large) h.large (by norm_num)
  filter_upwards [hh,hm] with i hi ht
  have hx : (4*(b i+1)*b i)^2 < u i := by exact_mod_cast hi
  have he := Nat.mul_le_mul hx.le ht
  have hu : (4*m i*(b i+1)*b i)^2 ≤ (u i)^2 := by
    rw [sq (u i)]; exact le_trans (le_of_eq (by ring)) he
  exact le_of_pow_le_pow_left₀ (by omega) (Nat.zero_le _) hu

theorem pruned (hm : ∀ᶠ i in atTop, (m i)^2 ≤ u i)
    (hw : OrderAt u w q) (hq : 0.15 ≤ q) :
    Tendsto (fun i => fraction (expunge (u i) (b i) (m i) (w i))) atTop (𝓝 0) := by
  have he := (((h.amount.mul (tip_rate h)).mul
    ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)).mul (ceiling_rate h))).div hw).zero
      h.large (by linarith [tax_precise])
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · exact Eventually.of_forall fun _ => fraction_nonneg _
  filter_upwards [h.large.eventually (eventually_gt_atTop 0),h.small.pos,room h hm,hw.pos]
    with i hn hb hh hp
  exact expunge_bound hn (by exact_mod_cast hb) hh hp
end Large

end Response.Zigzag.Replica
end
#print axioms Response.Zigzag.Replica.Large.pruned
