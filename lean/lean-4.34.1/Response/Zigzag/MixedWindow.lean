module

public import Response.Zigzag.Sampling
public import Response.Zigzag.Actual
public import Response.Zigzag.Median
public import Response.Zigzag.Upper
public import Response.Zigzag.Global
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Mixed
open Tilt
variable {n b q m t : ℕ} {K : ℝ}

theorem tilt_cap (h : Bracket n b K) (hf : fits n b q) :
    yStar b (X n b q) (J K q) ≤ 4+2*(b:ℝ) := by
  have hb := h.size
  have hj := (h.room (budget hf)).1
  have hg : 2 ≤ gap b (yStar b (X n b q) (J K q)) := by
    rw [gap_eq (by omega) (stationary h (budget hf)),le_sub_comm,div_le_iff₀ hj]
    unfold X J
    linarith [h.high,Nat.cast_nonneg (α := ℝ) q]
  have hp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hx := log_le_log (exp_pos _) (bound_exp hb hg)
  rw [log_exp,log_mul (by positivity) (by positivity),log_mul (by norm_num) hp.ne',log_pow] at hx
  linarith [log_le_sub_one_of_pos hp,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) hp.le]

def fee (n b : ℕ) := Tilt.slope n b + (b+1:ℝ)*(4+2*b)

theorem fee_nn (n b : ℕ) : 0 ≤ fee n b := by unfold fee; have := slope_nn n b; positivity

theorem residual_bound (h : narrow n b K) (hn : 8*b ≤ n) (hf : fits n b q)
    (ht : 20*t*(b+1) ≤ n) :
    termWeight (remnant n b t) b (K-t) q ≤ exp (t * fee n b) * termWeight n b K q := by
  have hb := h.1.size
  have hn' : 0 < n := by omega
  have hr := residual h ht
  have hv : n ≤ 2*remnant n b t := by unfold remnant; rw [Nat.mul_sub];apply Nat.le_sub_of_add_le;nlinarith
  have hf' : 20*q*b ≤ 2*remnant n b t := le_trans hf hv
  have hx : X (remnant n b t) b q = X n b q - t*(b+1:ℝ) := by
    unfold X remnant
    rw [Nat.cast_sub (by nlinarith : t*(b+1) ≤ n)]
    push_cast;ring
  have hj : J (K-t) q = J K q - t := by unfold J;ring
  have hs : 1 ≤ X (remnant n b t) b q := by
    have hh : 20*(q:ℝ)*b ≤ 2*(remnant n b t:ℝ) := by exact_mod_cast hf'
    have hh' : 2 ≤ (remnant n b t:ℝ) := by exact_mod_cast (show 2 ≤ remnant n b t by omega)
    unfold X;linarith
  let y := yStar b (X n b q) (J K q)
  have hy : y ≤ 4+2*(b:ℝ) := tilt_cap h.1 hf
  have hc := tilt_min (by omega : 2 ≤ b) (hr.room hf').1 (stationary hr hf') y
  have ha := tangent (show 0 < X n b q by rw [hx] at hs;linarith [show 0 ≤ (t:ℝ)*(b+1) by positivity])
    (zero_lt_one.trans_le hs)
  have hd := tangent (hr.room hf').1 (h.1.room (budget hf)).1
  have he : log (J K q)-log (Tilt.Z b y) ≤ Tilt.slope n b := by
    have hh := abs_le.mp (slope_bound h.1 (by omega) (budget hf))
    unfold y;linarith
  have hg : 0 ≤ X n b q - X (remnant n b t) b q := by rw [hx];linarith [show 0 ≤ (t:ℝ)*(b+1) by positivity]
  have hu := mul_nonneg hg (log_nonneg hs)
  rw [termWeight,termWeight,← exp_add,exp_le_exp]
  have he' := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg t)
  have hy' := mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ (t:ℝ)*(b+1))
  unfold logWeight free fee at *
  rw [hx,hj] at hc ⊢
  rw [hx] at ha hu
  rw [hj] at hd
  dsimp only [y] at *
  linarith
end Mixed

namespace Mixed
open Tilt
variable {n b q m t : ℕ} {K : ℝ}

theorem per_subset (h : narrow n b K) (hn : 8*b ≤ n) (hm : 20*m*(b+1) ≤ n)
    (T : Finset (Label n b)) (U : Finset (Label n (b+1))) :
    fixed K m U T ≤ exp (U.card * fee n b) * weight K T := by
  by_cases hh : allowed m T U
  · have ht := (Nat.mul_le_mul_right (b+1) (Nat.mul_le_mul_left 20 hh.2.2.2.1)).trans hm
    rw [fixed,ite_eq_left hh,weight,ite_eq_left ⟨hh.1,hh.2.1⟩]
    exact residual_bound h hn hh.2.1 ht
  rw [fixed,ite_eq_right hh]
  exact mul_nonneg (exp_pos _).le (valid _ _)

theorem sandwich (h : narrow n b K) (hn : 8*b ≤ n) (hm : 20*m*(b+1) ≤ n)
    (G : Graph n) :
    F b K G ≤ mixed b m K G ∧
    mixed b m K G ≤ F b K G + count (b+1) G * (log 2+fee n b) := by
  let k := count (b+1) G
  have he : (seen G (b+1)).card = k := rfl
  have hp := (pack n b K).positive (seen G b)
  constructor
  · apply log_le_log hp
    rw [as_sum,as_sum]
    apply sum_le_sum
    intro T _
    have ht : weight K T = fixed K m (∅ : Finset (Label n (b+1))) T := by
      simp [weight,fixed,allowed,apart,used,remnant]
    rw [ht]
    exact single_le_sum (f := fun U => fixed K m U T) (fun U _ => fixed_nn U T)
      (by simp : (∅ : Finset (Label n (b+1))) ∈ (seen G (b+1)).powerset)
  have hu : partition (mix b K m G) (seen G b) ≤
      partition (weight K) (seen G b) * exp (k * (log 2+fee n b)) := by
    rw [as_sum,as_sum,sum_mul]
    apply sum_le_sum
    intro T _
    have hh (U) (hU : U ∈ (seen G (b+1)).powerset) :
        fixed K m U T ≤ exp (k * fee n b) * weight K T := by
      have ha := card_le_card (mem_powerset.mp hU)
      rw [he] at ha
      apply (per_subset h hn hm T U).trans
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) (fee_nn _ _))) (valid _ _)
    apply (sum_le_sum hh).trans_eq
    rw [sum_const,nsmul_eq_mul,card_powerset,he,Nat.cast_pow,Nat.cast_ofNat,
      mul_add,exp_add,exp_natCast_mul _ (log 2),exp_log (by norm_num : (0:ℝ)<2)]
    ring
  have hx := log_le_log ((mix_pack G).positive _) hu
  rw [log_mul hp.ne' (exp_pos _).ne',log_exp] at hx
  exact hx
end Mixed

namespace Mixed
open Tilt
variable {n b : ℕ}

def excess_event (n b : ℕ) (W : ℝ) :=
  univ.filter (fun G : Graph n => W ≤ count (b+1) G * (log 2+fee n b))

theorem markov {W : ℝ} (hw : 0 < W) : fraction (excess_event n b W) ≤
    expected n (b+1) * (log 2+fee n b) / W := by
  have he : ((excess_event n b W).card:ℝ) * W ≤
      ∑ G : Graph n, count (b+1) G * (log 2+fee n b) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans (sum_le_sum (fun G hG => (mem_filter.mp hG).2))
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun G _ _ =>
      mul_nonneg (by positivity) (add_nonneg base_pos.le (fee_nn _ _)))
  rw [← sum_mul,mean_count] at he
  rw [fraction,div_le_div_iff₀ (by positivity) hw]
  exact he.trans_eq (by ring)

variable {u j : ℕ → ℕ} {a q : ℝ} {w : ℕ → ℝ}
theorem excess_small (h : Peak u j a) (hh : OrderAt u (fun i => expected (u i) (j i+1)) (a-1))
    (hw : OrderAt u w q) (hq : a-1 < q) :
    Tendsto (fun i => fraction (excess_event (u i) (j i) (w i))) atTop (𝓝 0) := by
  have hf := (h.small.add (OrderAt.fixed h.large zero_lt_one) h.large).mul
    ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<4)).add
      ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)).mul h.small) h.large)
  have he := (OrderAt.fixed h.large base_pos).add ((Tilt.slow h).add hf h.large) h.large
  have hz := ((hh.mul he).div hw).zero h.large (by norm_num;linarith)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
  · exact Eventually.of_forall fun _ => fraction_nonneg _
  filter_upwards [hw.pos] with i hi
  exact markov hi
end Mixed

namespace Mixed
open Tilt
variable {n b q : ℕ} {K L y : ℝ}

def steep (n b : ℕ) := 48*2^25*exp 1*(n:ℝ) ≤ (2:ℝ)^b

theorem lowerZ (hb : 50 ≤ b) (hg : gap b y ≤ 12) (hs : steep n b) :
    exp 1*n ≤ Tilt.Z b y := by
  obtain ⟨i,hi,hp⟩ := high hb hg
  obtain ⟨hl,hu⟩ := mem_Ico.mp hi
  have h : 2 ≤ b := by omega
  have h1 : p b y (i-1) ≤ 1 := by
    rw [← Tilt.total h y]
    exact single_le_sum (fun k _ => (p_pos h y k).le) (mem_Ico.mpr ⟨by omega,by omega⟩)
  have he := Tilt.ratio b (i-1) y
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i),Nat.cast_sub (by omega : 1 ≤ i),
    Nat.cast_one,sub_add_cancel] at he
  have h2 : (1/48:ℝ) * (i * (2:ℝ)^(i-1)) ≤ exp y := by
    apply (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ i * (2:ℝ)^(i-1))).trans
    rw [he]
    exact mul_le_of_le_one_left (exp_pos y).le h1
  have hu' : (2:ℝ)^b ≤ (2:ℝ)^(i-1)*2^25 := by
    rw [← pow_add];exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hh : (2:ℝ)^(i-1) ≤ i * (2:ℝ)^(i-1) :=
    le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show 1 ≤ i by omega))
  apply le_trans (b := exp y)
  · unfold steep at hs;linarith
  have hz : exp y = monomial y 1 := by norm_num [monomial,d,Nat.choose_eq_zero_of_lt]
  rw [hz]
  exact single_le_sum (fun k _ => (pos _ k).le) (mem_Ico.mpr ⟨le_rfl,h⟩)

theorem term_rise (hk : Bracket n b K) (hl : Bracket n b L) (hs : steep n b)
    (hf : fits n b q) (he : K ≤ L) :
    exp (L-K) * termWeight n b K q ≤ termWeight n b L q := by
  let z := yStar b (X n b q) (J L q)
  have hj := (hk.room (budget hf)).1
  have hy := (hl.room (budget hf)).1
  have hb := hl.size
  have ht := tangent hj hy
  have hh := tilt_min (by omega : 2 ≤ b) hj (stationary hk (budget hf)) z
  have hz : exp 1 * J L q ≤ Tilt.Z b z := by
    have hu : J L q ≤ n := by
      have h50 : (50:ℝ) ≤ b := by exact_mod_cast hb
      have hi := mul_le_mul_of_nonneg_right h50 hl.pos.le
      unfold J
      linarith [hl.low,hl.pos,Nat.cast_nonneg (α := ℝ) q]
    exact (mul_le_mul_of_nonneg_left hu (exp_pos _).le).trans (lowerZ hb
      ((gap_eq (by omega : 2 ≤ b) (stationary hl (budget hf))).le.trans
        (hl.room (budget hf)).2.2.2.2) hs)
  have ha := log_le_log (mul_pos (exp_pos _) hy) hz
  rw [log_mul (exp_pos _).ne' hy.ne',log_exp] at ha
  have hx := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr (show J K q ≤ J L q by unfold J;linarith))
  rw [termWeight,termWeight,← exp_add,exp_le_exp]
  have hv : L-K = J L q - J K q := by unfold J;ring
  rw [hv]
  unfold logWeight free at *
  dsimp only [z] at *
  linarith
end Mixed

namespace Mixed
open Tilt
variable {n b : ℕ} {K L : ℝ}

theorem rise (hk : Bracket n b K) (hl : Bracket n b L) (hs : steep n b)
    (he : K ≤ L) (G : Graph n) : L-K ≤ F b L G - F b K G := by
  have hh : exp (L-K) * partition (weight K) (seen G b) ≤ partition (weight L) (seen G b) := by
    rw [as_sum,as_sum,mul_sum]
    apply sum_le_sum
    intro T _
    unfold weight
    split
    · rename_i h;exact term_rise hk hl hs h.2 he
    simp
  have hp := (pack n b K).positive (seen G b)
  have hz := log_le_log (mul_pos (exp_pos _) hp) hh
  rw [log_mul (exp_pos _).ne' hp.ne',log_exp] at hz
  exact le_sub_iff_add_le.mpr hz

theorem eventual_steep {u j : ℕ → ℕ} {a : ℝ} (h : Peak u j a) :
    ∀ᶠ i in atTop, steep (u i) (j i) := by
  have hh := ((OrderAt.fixed h.large (by positivity : (0:ℝ)<48*2^25*exp 1)).mul
    (OrderAt.base h.large)).smaller h.dyadic h.large (by norm_num)
  exact hh.mono fun _ hi => hi.le
end Mixed

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Mixed
open Tilt
variable {n b m : ℕ} {K L M c W r : ℝ} {G H : Graph n}

theorem almost_rise (hk : Bracket n b K) (hl : Bracket n b L) (hs : steep n b)
    (hn : 4*b ≤ n) (hr : 0 ≤ r) (he : K ≤ L+r) (G : Graph n) :
    L-K ≤ F b L G - F b K G + r*Tilt.slope n b := by
  have hp := slope_nn n b
  rcases le_total K L with h|h
  · exact (rise hk hl hs h G).trans (le_add_of_nonneg_right (mul_nonneg hr hp))
  have hh := lipschitz hk hl hn G
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at hh
  have hx := (le_abs_self _).trans (hh.trans (mul_le_mul_of_nonneg_right (by linarith : K-L ≤ r) hp))
  linarith

theorem trim_mono (n b : ℕ) : Monotone (trim n b) := by
  intro x y he
  unfold trim project
  exact min_le_min le_rfl (min_le_min le_rfl (max_le_max he le_rfl))

def event (n b m : ℕ) (M c r W : ℝ) :=
  (Tilt.outside n b m r ∪ excess_event n b W) ∪ Test.outside n b (trim n b M) c W

theorem recover (hn : 8*b ≤ n) (hm : 20*m*(b+1) ≤ n) (hG : G ∉ event n b m M c r W) :
    |F b (trim n b M) G - c| ≤ W ∧ ∃ K, narrow n b K ∧ |F b K G| ≤ r+W ∧ |(chi G:ℝ)-K| ≤ r := by
  simp only [event,Tilt.outside,excess_event,Test.outside,mem_union,mem_filter,mem_univ,
    true_and,not_or,not_not,not_le] at hG
  obtain ⟨⟨⟨K,hk,hf,hc⟩,he⟩,hh⟩ := hG
  refine ⟨hh.le,K,hk,?_,hc⟩
  have hx := sandwich hk hn hm G
  rw [abs_le] at hf ⊢
  constructor <;> linarith [abs_nonneg (F b (trim n b M) G - c)]

theorem pair_width (hu : 0 < n) (hb : 50 ≤ b) (hs : steep n b) (hn : 8*b ≤ n)
    (hm : 20*m*(b+1) ≤ n) (hr : 0 ≤ r) (hG : G ∉ event n b m M c r W)
    (hH : H ∉ event n b m M c r W) (hg : (chi G:ℝ) ≤ M) (hh : M ≤ chi H) :
    (chi H:ℝ)-chi G ≤ 4*W + r*(4+2*Tilt.slope n b) := by
  obtain ⟨hg',K,hk,hf,hc⟩ := recover hn hm hG
  obtain ⟨hh',L,hl,hf',hc'⟩ := recover hn hm hH
  rw [abs_le] at hg' hh' hf hf' hc hc'
  have ha := trim_dist hk (K-r)
  have he := trim_dist hl (L+r)
  rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg hr,abs_le] at ha
  rw [add_sub_cancel_left,abs_of_nonneg hr,abs_le] at he
  have ht := (trim_ok hu hb M).1
  have h1 := trim_mono n b (show K-r ≤ M by linarith)
  have h2 := trim_mono n b (show M ≤ L+r by linarith)
  have h3 := almost_rise hk.1 ht hs (by omega) hr (by linarith) G
  have h4 := almost_rise ht hl.1 hs (by omega) hr (by linarith) H
  linarith
end Mixed

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Mixed
open Tilt
variable {n b m : ℕ} {M c W r : ℝ} {S : Finset (Graph n)}

theorem exist_good (p : ℝ → Prop) (hp : 1/2 ≤ prob n p) (hS : fraction S < 1/2) :
    ∃ G : Graph n, G ∉ S ∧ p (chi G) := by
  by_contra! hh
  have he : univ.filter (fun G : Graph n => p (chi G)) ⊆ S := by
    intro G hG
    by_contra hn
    exact hh G hn (mem_filter.mp hG).2
  have ht : prob n p ≤ fraction S :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card he)) (by positivity)
  linarith

theorem sub_bound (p : ℝ → Prop)
    (he : ∀ X : Graph n, p (chi X) → X ∈ S) :
    prob n p ≤ fraction S :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (fun X hX =>
    he X (mem_filter.mp hX).2))) (by positivity)

theorem median_bound (hu : 0 < n) (hb : 50 ≤ b) (hs : steep n b) (hn : 8*b ≤ n)
    (hm : 20*m*(b+1) ≤ n) (hr : 0 ≤ r) (hmed : median n M)
    (hS : fraction (event n b m M c r W) < 1/2) {t : ℝ}
    (ht : 4*W + r*(4+2*Tilt.slope n b) ≤ t) :
    1-fraction (event n b m M c r W) ≤ prob n (fun x => |x-M| ≤ t) := by
  obtain ⟨G,hG,hg⟩ := exist_good _ hmed.1 hS
  obtain ⟨H,hH,hh⟩ := exist_good _ hmed.2 hS
  let p : ℝ → Prop := fun x => ¬|x-M| ≤ t
  have hx : prob n p ≤ fraction (event n b m M c r W) := by
    apply sub_bound
    intro X hX
    by_contra hx
    apply hX
    rw [abs_le]
    rcases le_total (chi X:ℝ) M with hl|hl
    · have h1 := pair_width hu hb hs hn hm hr hx hH hl hh
      constructor <;> linarith
    have h1 := pair_width hu hb hs hn hm hr hG hx hg hl
    constructor <;> linarith
  unfold p at hx
  linarith [complement n (fun x => |x-M| ≤ t)]

theorem event_bound (n b m : ℕ) (M c r W : ℝ) :
    fraction (event n b m M c r W) ≤
      fraction (Tilt.outside n b m r) + fraction (excess_event n b W) +
        fraction (Test.outside n b (trim n b M) c W) :=
  (union_bound (Subset.refl _)).trans (add_le_add (union_bound (Subset.refl _)) le_rfl)
end Mixed

namespace Mixed
open Tilt
variable {u b m : ℕ → ℕ} {a q : ℝ} {M t w : ℕ → ℝ} (h : Peak u b a)

include h
theorem window (ha : 1 < a) (ha' : a ≤ 4/3)
    (hh : OrderAt u (fun i => expected (u i) (b i+1)) (a-1))
    (hm : ∀ᶠ i in atTop, m i ≤ stopAt (u i) (b i))
    (hk : ∀ᶠ i in atTop, narrow (u i) (b i) (M i))
    (hw : OrderAt u w q) (hq : 1-a/2 < q) :
    Tendsto (fun i => fraction (univ.filter (fun G : Graph (u i) =>
      w i ≤ |mixed (b i) (m i) (M i) G - Sampling.location (u i) (b i) (M i)|))) atTop (𝓝 0) := by
  have hw' : OrderAt u (fun i => w i/2) q := by
    simpa using hw.div (OrderAt.fixed h.large (by norm_num : (0:ℝ)<2))
  have hs := Sampling.window h ha ha' hq hw' (hk.mono fun _ hi => hi.1)
  have he := hs.add (excess_small h hh hw' (by linarith))
  rw [zero_add] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · exact Eventually.of_forall fun _ => fraction_nonneg _
  filter_upwards [mix_sizes h hm,hk] with i hi hl
  apply union_bound
  intro G hG
  by_contra hn
  simp only [Test.outside,excess_event,mem_union,mem_filter,mem_univ,true_and,not_or,not_le] at hn
  have hu := sandwich hl hi.2.2.1 hi.2.2.2 G
  have hx := (mem_filter.mp hG).2
  have ht := abs_lt.mp hn.1
  apply (not_lt.mpr hx)
  rw [abs_lt]
  unfold Sampling.location at *
  constructor <;> linarith
end Mixed

namespace Mixed
open Tilt
variable {u b m : ℕ → ℕ} {a q : ℝ} {M t : ℕ → ℝ} (h : Peak u b a)

include h
theorem upper (ha : 1 < a) (ha' : a ≤ 4/3)
    (hh : OrderAt u (fun i => expected (u i) (b i+1)) (a-1))
    (hm : ∀ᶠ i in atTop, m i ≤ stopAt (u i) (b i))
    (hc : MixedComparison u b m a)
    (hM : ∀ i, median (u i) (M i))
    (ht : OrderAt u t q) (hq : 1-a/2 < q) :
    Tendsto (fun i => prob (u i) (fun x => |x-M i| ≤ t i)) atTop (𝓝 1) := by
  obtain ⟨v,hv,hc'⟩ := hc
  let r i := (u i:ℝ)^v
  let w i := (u i:ℝ)^((1-a/2+q)/2)
  let k i := trim (u i) (b i) (M i)
  let c i := Sampling.location (u i) (b i) (k i)
  let E i := event (u i) (b i) (m i) (M i) (c i) (r i) (w i)
  have hr : OrderAt u r v := by simpa only [mul_one] using (OrderAt.base h.large).power v
  have hw : OrderAt u w ((1-a/2+q)/2) := by
    simpa only [mul_one] using (OrderAt.base h.large).power ((1-a/2+q)/2)
  have hk : ∀ᶠ i in atTop, Bracket (u i) (b i) (k i) := by
    filter_upwards [mix_sizes h hm] with i hi using (trim_ok hi.1 hi.2.1 _).1
  have hF := Sampling.window h ha ha' (by linarith : 1-a/2 < (1-a/2+q)/2) hw hk
  have hu := (hc'.add (excess_small h hh hw (by linarith))).add hF
  rw [zero_add,zero_add] at hu
  have he : Tendsto (fun i => fraction (E i)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · exact Eventually.of_forall fun _ => fraction_nonneg _
    exact Eventually.of_forall fun i => event_bound _ _ _ _ _ _ _
  have hx := (tendsto_const_nhds (x := (1:ℝ))).sub he
  rw [sub_zero] at hx
  have h4 := OrderAt.fixed h.large (by norm_num : (0:ℝ)<4)
  have hy := ((h4.mul hw).add (hr.mul (h4.add
    ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)).mul (Tilt.slow h)) h.large)) h.large).smaller
      ht h.large (by simp only [zero_add,max_self,add_zero,max_lt_iff]; constructor <;> linarith)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hx tendsto_const_nhds
  · filter_upwards [mix_sizes h hm, eventual_steep h,hr.pos,
      he.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),hy] with i hi hs hp hE hT
    exact median_bound hi.1 hi.2.1 hs hi.2.2.1 hi.2.2.2 hp.le (hM i) hE hT.le
  exact Eventually.of_forall fun _ => prob_le _
end Mixed

namespace Mixed
open Tilt
variable {u m : ℕ → ℕ} {p : ℝ}

theorem previous (hu : Tendsto u atTop atTop) (hp : Tendsto (phase ∘ u) atTop (𝓝 p)) :
    OrderAt u (fun i => expected (u i) (cap (u i)-1+1)) (1+p-1) := by
  rw [show 1+p-1=p by ring]
  apply (cap_amount hu hp).cong
  filter_upwards [(large_cap.comp hu).eventually (eventually_ge_atTop 1)] with i hi
  change 1 ≤ (cap (u i):ℝ) at hi
  have he : 1 ≤ cap (u i) := by exact_mod_cast hi
  rw [Nat.sub_add_cancel he]

theorem upper_side (hu : Tendsto u atTop atTop) (hp : Tendsto (phase ∘ u) atTop (𝓝 p))
    (h0 : 0 < p) (h1 : p ≤ 1/3)
    (hm : ∀ᶠ i in atTop, (m i)^2 ≤ u i)
    (hc : MixedComparison u (fun i => cap (u i)-1) m (1+p))
    {s : ℝ} (hs : 0 < s) :
    Tendsto (fun i => prob (u i) (fun x => |x-middle (u i)| ≤ (u i:ℝ)^(zig p + s))) atTop (𝓝 1) := by
  have hh := peak_previous hu hp
  have ht := (OrderAt.base hu).power (zig p+s)
  rw [mul_one] at ht
  apply upper hh (by linarith) (by linarith) (previous hu hp) (smaller_cutoff hh hm) hc
    (fun i => Classical.choose_spec (has_median (u i))) ht
  unfold zig
  rw [max_eq_right (by linarith : p ≤ 1-p)]
  linarith
end Mixed

namespace Mixed
open Tilt
variable {u m : ℕ → ℕ} {p : ℝ}

theorem low_phase (hu : Tendsto u atTop atTop) (hp : Tendsto (phase ∘ u) atTop (𝓝 p))
    (h0 : 0 ≤ p) (h1 : p ≤ 1/3)
    (hm : ∀ᶠ i in atTop, (m i)^2 ≤ u i)
    (hc : MixedComparison u (fun i => cap (u i)-1) m (1+p)) : LocalWindow u p := by
  intro s hs
  refine ⟨?_,lower_side hu hp h0 (by linarith) hm hc hs⟩
  rcases h0.eq_or_lt with he|he
  · exact endpoint_upper (.inl he.symm) hu hs
  exact ⟨fun i => middle (u i),upper_side hu hp he h1 hm hc hs⟩
end Mixed

#print axioms Response.Zigzag.Replica.Mixed.window
#print axioms Response.Zigzag.Replica.Mixed.low_phase

end Response.Zigzag.Replica
end
