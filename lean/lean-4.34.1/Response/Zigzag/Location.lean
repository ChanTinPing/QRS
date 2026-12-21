module

public import Response.Zigzag.Pruning
public import Mathlib.Topology.MetricSpace.Lipschitz
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Root
open Tilt
variable {n b q : ℕ} {K : ℝ}

theorem insertion (h : Bracket n b K) (hf : fits n b (q+1)) :
    termWeight n b K (q+1) ≤ (n:ℝ)*b*(d b/(X n b (q+1))^b)*termWeight n b K q := by
  have hj : J K (q+1) = J K q - 1 := by unfold J; push_cast; ring
  have hx : X n b (q+1) = X n b q - b := by unfold X; push_cast; ring
  obtain ⟨hp,_,h1,_,_⟩ := h.room (budget hf)
  have hu := (lt_div_iff₀ hp).mp h1
  rw [hj] at hp
  rw [hx,hj] at hu
  have hb : (50:ℝ) ≤ b := by exact_mod_cast h.size
  let y := yStar b (X n b q) (J K q)
  have hg : 2 ≤ gap b y := by
    rw [gap_eq (by have := h.size;omega) (stationary h (budget (fits_before hf))),le_sub_comm,
      div_le_iff₀ (by linarith : 0 < J K q)]
    unfold X J
    linarith [h.high,Nat.cast_nonneg (α := ℝ) q]
  have hs := stationary h (budget hf)
  have h2 : 2 ≤ b := by have := h.size;omega
  have hj' : J K q ≤ n := by unfold J;nlinarith [h.low,h.pos,Nat.cast_nonneg (α := ℝ) q]
  unfold termWeight
  generalize yStar b (X n b (q+1)) (J K (q+1)) = z at hs ⊢
  rw [hx,hj] at hs ⊢
  have hv := exp_le_exp.mpr (upper_log h2 (by linarith) (by linarith) hs y)
  rw [exp_sub,exp_sub,exp_sub,exp_add,exp_log (by linarith : 0 < J K q),
    exp_log (z_pos h2 y),exp_natCast_mul _ (log (X n b q-b)),exp_log (by linarith : 0 < X n b q-b)] at hv
  rw [← div_le_iff₀ (exp_pos _)]
  apply hv.trans
  have ht : J K q*p b y b*(d b/(X n b q-b)^b) = J K q*exp (b*y)/Tilt.Z b y/(X n b q-b)^b := by
    have := d_pos b
    unfold p monomial
    field_simp
  rw [← ht]
  apply mul_le_mul_of_nonneg_right (mul_le_mul hj' (top_term h.size hg) (p_pos h2 y b).le
    (by positivity))
  have := d_pos b
  have : 0 < X n b q-b := by linarith
  positivity
end Root

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Root
open Tilt
variable {n b q : ℕ} {K : ℝ}

theorem counting (hf : fits n b q) :
    (q+1:ℝ) * annealed n b (q+1) * d b ≤ annealed n b q * (X n b q)^b := by
  have he : (X n b q)^b = ((n-q*b:ℕ):ℝ)^b := by
    unfold X
    unfold fits at hf
    rw [Nat.cast_sub (by nlinarith : q*b ≤ n),Nat.cast_mul]
  have ha := Nat.mul_le_mul_right b.factorial (mats_step n b q)
  have hh : (mats n b (q+1)).card * (q+1) * b.factorial ≤ (mats n b q).card * (n-q*b)^b := by
    apply ha.trans
    rw [mul_assoc,mul_comm (Nat.choose _ _),← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
  rw [he,annealed,annealed,d,pow_succ]
  field_simp
  have ht := Nat.cast_le (α := ℝ) |>.mpr hh
  push_cast at ht
  linarith

theorem residual_power (h : Bracket n b K) (hn : 4*b^2 ≤ n) (hf : fits n b (q+1)) :
    (X n b q)^b ≤ 2*(X n b (q+1))^b := by
  have hb := h.size
  have he : 20 * (q+1:ℝ)*b ≤ n := by exact_mod_cast hf
  have ht : 4*(b:ℝ)^2 ≤ n := by exact_mod_cast hn
  have hj : 0 < X n b q := by
    unfold X
    nlinarith [show 0 ≤ (q:ℝ)*b by positivity, show 50 ≤ (b:ℝ) by exact_mod_cast hb]
  have hu : 2*(b:ℝ)^2 ≤ X n b q := by unfold X;linarith [Nat.cast_nonneg (α := ℝ) b]
  have hx : X n b (q+1) = X n b q - b := by unfold X;push_cast;ring
  have hd : -2 ≤ -((b:ℝ)/X n b q) := by
    field_simp
    nlinarith [show 50 ≤ (b:ℝ) by exact_mod_cast hb]
  have ha := one_add_mul_le_pow hd b
  rw [show 1 + -((b:ℝ)/X n b q) = X n b (q+1)/X n b q by rw [hx];field_simp;ring,
    div_pow,le_div_iff₀ (by positivity)] at ha
  have hy : 1/2 ≤ 1+b*(-((b:ℝ)/X n b q)) := by field_simp;linarith
  linarith [mul_le_mul_of_nonneg_right hy (by positivity : 0 ≤ (X n b q)^b)]
end Root

namespace Root
open Tilt
variable {n b q : ℕ} {K : ℝ}

theorem growth (h : Bracket n b K) (hn : 4*b^2 ≤ n) (hf : fits n b (q+1)) :
    (q+1:ℝ) * (annealed n b (q+1) * termWeight n b K (q+1)) ≤
      (2*n*b:ℝ) * (annealed n b q * termWeight n b K q) := by
  have hh := counting (fits_before hf)
  have he := hh.trans (mul_le_mul_of_nonneg_left (residual_power h hn hf)
    (by unfold annealed;positivity))
  have hk : 0 < X n b (q+1) := by
    obtain ⟨hp,_,hh,_⟩ := h.room (budget hf)
    exact lt_trans hp (by simpa using (lt_div_iff₀ hp).mp hh)
  have hc : 0 ≤ annealed n b (q+1) := by unfold annealed;positivity
  rw [← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left (insertion h hf) (by positivity))
  have hu := mul_le_mul_of_nonneg_right he
    (by unfold termWeight;positivity : 0 ≤ (n:ℝ)*b*termWeight n b K q)
  field_simp
  linarith

theorem product (h : Bracket n b K) (hn : 4*b^2 ≤ n) (hf : fits n b q) :
    (q.factorial:ℝ) * (annealed n b q * termWeight n b K q) ≤
      (2*n*b:ℝ)^q * termWeight n b K 0 := by
  induction q with
  | zero =>
    have he : mats n b 0 = {∅} := by
      ext T; simp only [mem_mats,card_eq_zero,mem_singleton]
      exact and_iff_left_of_imp (by rintro rfl;simp [apart])
    simp [annealed,he]
  | succ q ih =>
    have hh := mul_le_mul_of_nonneg_left (growth h hn hf) (Nat.cast_nonneg (α := ℝ) q.factorial)
    have ht := mul_le_mul_of_nonneg_left (ih (fits_before hf)) (by positivity : 0 ≤ 2*(n:ℝ)*b)
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
    linarith
end Root

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Root
open Tilt
variable {n b q : ℕ} {K : ℝ}

def toll (n b : ℕ) := 2*(n:ℝ)/b + (n:ℝ)/b * log ((b:ℝ)^2)

theorem one_size (h : Bracket n b K) (hn : 4*b^2 ≤ n) (hf : fits n b q) :
    annealed n b q * termWeight n b K q ≤ exp (toll n b) * termWeight n b K 0 := by
  have hb : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by have := h.size;omega)
  have he : (q:ℝ) ≤ n/(b:ℝ) := by
    rw [le_div_iff₀ (by linarith : 0 < (b:ℝ))]
    unfold fits at hf
    exact_mod_cast (show q*b ≤ n by nlinarith)
  have hx := product h hn hf
  have ha := pow_div_factorial_le_exp _ (by positivity : 0 ≤ 2*(n:ℝ)/b) q
  have hq : 0 < (q.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [← le_div_iff₀' hq] at hx
  apply hx.trans
  rw [toll,exp_add,mul_right_comm _ (exp _)]
  have hw : (2*(n:ℝ)*b)^q * termWeight n b K 0 / q.factorial =
      ((2*(n:ℝ)/b)^q/q.factorial * termWeight n b K 0) * exp (q * log ((b:ℝ)^2)) := by
    have := lt_of_lt_of_le zero_lt_one hb
    rw [exp_natCast_mul,exp_log (by positivity)]
    rw [show 2*(n:ℝ)*b = (2*(n:ℝ)/b)*b^2 by field_simp,mul_pow]
    ring
  rw [hw]
  exact mul_le_mul (mul_le_mul_of_nonneg_right ha (exp_pos _).le) (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right he (log_nonneg (one_le_pow₀ hb)))) (exp_pos _).le
    (mul_nonneg (exp_pos _).le (exp_pos _).le)

def number (n b q : ℕ) (G : Graph n) := ∑ T ∈ mats n b q, miss (Zigzag.holes T) G

theorem number_sum (n b q : ℕ) :
    ∑ G : Graph n, number n b q G = Fintype.card (Graph n) * annealed n b q := by
  have hh (T) (hT : T ∈ mats n b q) : ∑ G : Graph n, miss (Zigzag.holes T) G =
      Fintype.card (Graph n) / (2^(b.choose 2):ℝ)^q := by
    obtain ⟨he,ha⟩ := mem_mats.mp hT
    rw [mass_miss (holes_pairs T),holes_card ha,he,Nat.mul_comm q,pow_mul]
  unfold number
  rw [sum_comm,sum_congr rfl hh,sum_const,nsmul_eq_mul,annealed]
  ring

end Root

namespace Root
open Tilt
variable {n b q : ℕ} {K : ℝ}

theorem bill (h : Bracket n b K) (G : Graph n) :
    partition (weight K) (seen G b) =
      ∑ q ∈ range (n+1), number n b q G * raw n b K q := by
  have he (q : ℕ) : number n b q G * raw n b K q =
      ∑ T : Finset (Label n b), if T.card = q then term (weight K) (seen G b) T else 0 := by
    rw [number,sum_mul]
    have hm : mats n b q = univ.filter (fun T => T.card = q ∧ apart T) := by
      ext T; simp [mem_mats]
    rw [hm,sum_filter]
    apply sum_congr rfl
    intro T _
    by_cases hT : T.card = q
    · simp only [hT,term,weight,raw,miss,← alive]
      split_ifs <;> simp_all
    simp [hT]
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  by_cases hx : term (weight K) (seen G b) T = 0
  · simp [hx]
  have ht : weight K T ≠ 0 := by intro hz;apply hx;simp [term,hz]
  have hu := (feasible ht).2
  have hb := h.size
  unfold fits at hu
  have hn : T.card < n+1 := by nlinarith
  simp [hn]

theorem total_bill (h : Bracket n b K) (hn : 4*b^2 ≤ n) :
    ∑ G : Graph n, partition (weight K) (seen G b) ≤
      Fintype.card (Graph n) * ((n+1:ℝ)*exp (toll n b)*termWeight n b K 0) := by
  simp_rw [bill h]
  rw [sum_comm]
  have he (q : ℕ) (_ : q ∈ range (n+1)) :
      (∑ G : Graph n, number n b q G * raw n b K q) ≤
        Fintype.card (Graph n) * (exp (toll n b)*termWeight n b K 0) := by
    rw [← sum_mul,number_sum,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [raw]
    split
    · exact one_size h hn ‹_›
    rw [mul_zero]
    exact mul_nonneg (exp_pos _).le (exp_pos _).le
  apply (sum_le_sum he).trans_eq
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ];ring
end Root

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Root
open Tilt
variable {n b q : ℕ} {K : ℝ}

def base (n b : ℕ) (K : ℝ) := log (termWeight n b K 0)
def overhead (n b : ℕ) := 2*log ((n:ℝ)+1) + toll n b

def large (n b : ℕ) (K : ℝ) :=
  univ.filter (fun G : Graph n => base n b K + overhead n b ≤ F b K G)

theorem graph_base (G : Graph n) : base n b K ≤ F b K G := by
  apply log_le_log (show 0 < termWeight n b K 0 from exp_pos _)
  rw [as_sum]
  have ht : termWeight n b K 0 = weight K (∅ : Finset (Label n b)) := by simp [weight,apart,fits]
  rw [ht]
  exact single_le_sum (fun T _ => valid K T) (by simp)

theorem graph_tail (h : Bracket n b K) (hn : 4*b^2 ≤ n) :
    fraction (large n b K) ≤ 1/(n+1:ℝ) := by
  have hh : (large n b K).card * exp (base n b K + overhead n b) ≤
      ∑ G : Graph n, partition (weight K) (seen G b) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (large n b K))
      (fun G _ _ => ((pack n b K).positive _).le))
    apply sum_le_sum
    intro G hG
    have hu := exp_le_exp.mpr (mem_filter.mp hG).2
    exact hu.trans_eq (exp_log ((pack n b K).positive _))
  have he := hh.trans (total_bill h hn)
  have hp : 0 < termWeight n b K 0 := exp_pos _
  rw [base,overhead,exp_add,exp_log hp,exp_add,two_mul,exp_add,exp_log (by positivity)] at he
  rw [fraction, div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (n+1:ℝ)*exp (toll n b)*termWeight n b K 0 by positivity)
  linarith

end Root

namespace Root
open Tilt
variable {n b q : ℕ} {K : ℝ}

def atGap (n b : ℕ) (g : ℝ) := (n:ℝ)/(b-g)
def angle (n b : ℕ) (g : ℝ) := yStar b n (atGap n b g)

theorem identity (hn : 0 < n) (hb : 2 ≤ b) {g : ℝ} (hg : g < b) :
    base n b (atGap n b g) / n =
    -1 + (g*(angle n b g - log n) - log (d b/(n:ℝ)^b) - log (atGap n b g) + 1 -
      log (p b (angle n b g) b)) / (b-g) := by
  let y := angle n b g
  let k := atGap n b g
  have hp := d_pos b
  have hk : 0 < k := div_pos (by positivity) (sub_pos.mpr hg)
  have he : k*((b:ℝ)-g) = n := div_mul_cancel₀ _ (sub_pos.mpr hg).ne'
  have ht : base n b k = logWeight b n k y := by
    simp [base,termWeight,X,J,k,y,angle]
  rw [ht,log_div hp.ne' (by positivity),log_pow,p,monomial,
    log_div (by positivity) (z_pos hb _).ne',log_div (exp_pos _).ne' hp.ne',log_exp]
  change logWeight b n k y / n = -1 + (g*(y-log n) - (log (d b) - b*log n) - log k + 1 -
    (b*y-log (d b)-log (Tilt.Z b y))) / (b-g)
  unfold logWeight free Tilt.g
  rw [show (b:ℝ)-g = n/k from (eq_div_iff hk.ne').mpr (by linarith)]
  field_simp
  linarith [congrArg (·*y) he,congrArg (·*log n) he]

theorem narrow_gap (hn : 0 < n) (hb : 50 ≤ b) {g : ℝ} (hl : 2 ≤ g) (hu : g ≤ 4) :
    narrow n b (atGap n b g) := by
  have hh : (50:ℝ) ≤ b := by exact_mod_cast hb
  have hp : 0 < atGap n b g := div_pos (by positivity) (by linarith)
  have he : atGap n b g*((b:ℝ)-g) = n := div_mul_cancel₀ _ (by linarith : (b:ℝ)-g ≠ 0)
  exact ⟨⟨hb,hp,by nlinarith,by nlinarith⟩,by nlinarith⟩

end Root

namespace Root
open Tilt
variable {n b : ℕ} {g y : ℝ}

theorem tilt_low (hb : 50 ≤ b) (hg : gap b y ≤ 12) :
    (2:ℝ)^b / (48*2^25) ≤ exp y := by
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
  linarith

theorem at_gap (hn : 0 < n) (hb : 50 ≤ b) (hl : 2 ≤ g) (hu : g ≤ 4) :
    gap b (angle n b g) = g := by
  have h := narrow_gap hn hb hl hu
  have hh : critical b n (atGap n b g) (angle n b g) := by
    simpa [angle,X,J] using stationary h.1 (q := 0) (by simp)
  rw [gap_eq (by omega) hh,atGap,div_div_eq_mul_div]
  field_simp
  ring

variable {u j : ℕ → ℕ} {a : ℝ} (h : Peak u j a)
include h
theorem regular (hl : 2 ≤ g) (hu : g ≤ 4) : ∀ᶠ i in atTop,
    0 < u i ∧ 50 ≤ j i ∧ gap (j i) (angle (u i) (j i) g) = g := by
  filter_upwards [h.large.eventually (eventually_gt_atTop 0),
    h.big.eventually (eventually_ge_atTop 50)] with i hi hb
  have hv : 50 ≤ j i := by exact_mod_cast hb
  exact ⟨hi,hv,at_gap hi hv hl hu⟩

end Root

namespace Root
open Tilt
variable {u j : ℕ → ℕ} {a g : ℝ} (h : Peak u j a)

theorem sandwich_order {x y z : ℕ → ℝ} (hx : OrderAt u x a) (hz : OrderAt u z a)
    (hu : Tendsto u atTop atTop) (he : ∀ᶠ i in atTop, x i ≤ y i ∧ y i ≤ z i) : OrderAt u y a := by
  have hp := hx.pos.and (he.and ((large_log.comp hu).eventually (eventually_gt_atTop 0)))
  refine ⟨hp.mono (fun _ hi => hi.1.trans_le hi.2.1.1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hx.rate hz.rate ?_ ?_⟩
  · filter_upwards [hp] with i hi
    exact div_le_div_of_nonneg_right (log_le_log hi.1 hi.2.1.1) hi.2.2.le
  filter_upwards [hp] with i hi
  exact div_le_div_of_nonneg_right (log_le_log (hi.1.trans_le hi.2.1.1) hi.2.1.2) hi.2.2.le

include h
theorem angle_order (hl : 2 ≤ g) (hu : g ≤ 4) :
    Tendsto (fun i => angle (u i) (j i) g/log (u i)) atTop (𝓝 2) := by
  have hx := h.dyadic.div (OrderAt.fixed h.large (by positivity : 0 < (48:ℝ)*2^25))
  have hz := ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<4)).mul h.small).mul h.dyadic
  rw [sub_zero] at hx
  rw [zero_add,zero_add] at hz
  have hh : OrderAt u (fun i => exp (angle (u i) (j i) g)) 2 := by
    apply sandwich_order hx hz h.large
    filter_upwards [regular h hl hu] with i hi
    exact ⟨tilt_low hi.2.1 (by linarith [hi.2.2]),bound_exp hi.2.1 (by linarith [hi.2.2])⟩
  simpa only [log_exp] using hh.rate

theorem top_order (hl : 2 ≤ g) (hu : g ≤ 4) :
    OrderAt u (fun i => p (j i) (angle (u i) (j i) g) (j i)) 0 := by
  apply sandwich_order (OrderAt.fixed h.large floor_pos) h.small h.large
  filter_upwards [regular h hl hu] with i hi
  exact ⟨Tilt.lower hi.2.1 (by linarith [hi.2.2]),top_term hi.2.1 (by linarith [hi.2.2])⟩

end Root

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Root
open Tilt
variable {u j : ℕ → ℕ} {a g : ℝ} (h : Peak u j a)
include h

theorem k_order (g : ℝ) : OrderAt u (fun i => atGap (u i) (j i) g) 1 := by
  have hh := (tendsto_const_nhds (x := (1:ℝ))).sub ((tendsto_const_nhds (x := g)).div_atTop h.big)
  rw [sub_zero] at hh
  have hv := (OrderAt.base h.large).div (h.small.mul (OrderAt.times h.large zero_lt_one hh))
  rw [zero_add,sub_zero] at hv
  apply hv.cong
  filter_upwards [h.small.pos] with i hi
  rw [atGap,mul_sub,mul_one,mul_div_cancel₀ _ hi.ne']

theorem divisor_order : OrderAt u (fun i => d (j i)/(u i:ℝ)^(j i)) (-a) := by
  have hh := (falling h).div h.amount
  rw [zero_sub] at hh
  apply hh.cong
  filter_upwards [h.amount.pos] with i hi
  rw [← d_id]
  field_simp

theorem limit (hl : 2 ≤ g) (hu : g ≤ 4) :
    Tendsto (fun i => base (u i) (j i) (atGap (u i) (j i) g)/u i)
      atTop (𝓝 (-1 + (g + a - 1)/(2/log 2))) := by
  have ht := large_log.comp h.large
  have he := (angle_order h hl hu).sub (OrderAt.base h.large).rate
  have hh := (((((he.const_mul g).sub (divisor_order h).rate).sub (k_order h g).rate).add
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop ht)).sub (top_order h hl hu).rate)
  have hd := h.size.sub ((tendsto_const_nhds (x := g)).div_atTop ht)
  rw [sub_zero] at hd
  have hz := (hh.div hd (div_pos (by norm_num) base_pos).ne').const_add (-1)
  rw [show g*(2-1) - -a - 1 + 0 - 0 = g+a-1 by ring] at hz
  apply hz.congr'
  filter_upwards [regular h hl hu,ht.eventually (eventually_gt_atTop 0)] with i hi hp
  have hb : (50:ℝ) ≤ j i := by exact_mod_cast hi.2.1
  rw [identity hi.1 (by have := hi.2.1;omega) (by linarith : g < j i)]
  change 0 < log (u i) at hp
  simp only [Function.comp_apply,Pi.div_apply,← sub_div,← add_div,← mul_div_assoc]
  field_simp

end Root

namespace Root
open Tilt
variable {u j : ℕ → ℕ} {a : ℝ} (h : Peak u j a)
include h

theorem toll_small : Tendsto (fun i => overhead (u i) (j i)/u i) atTop (𝓝 0) := by
  have hn : Tendsto (fun i => (u i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp h.large
  have he := ((OrderAt.base h.large).add (OrderAt.fixed h.large zero_lt_one) h.large).rate
  have hl := log_ratio.comp hn
  have hu := (((he.mul hl).const_mul 2).add ((tendsto_const_nhds (x := (2:ℝ))).div_atTop h.big)).add
    ((log_ratio.comp h.big).const_mul 2)
  simp only [mul_zero,add_zero] at hu
  apply hu.congr'
  filter_upwards [(large_log.comp h.large).eventually (eventually_gt_atTop 0),
    h.small.pos,(OrderAt.base h.large).pos] with i hi hb hp
  change 0 < log (u i) at hi
  simp only [Function.comp_apply,overhead,toll,log_pow]
  push_cast
  field_simp
  ring

theorem enough : ∀ᶠ i in atTop, 4*(j i)^2 ≤ u i := by
  have hh := ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<4)).mul (h.small.nat 2)).smaller
      (OrderAt.base h.large) h.large (by norm_num)
  filter_upwards [hh] with i hi
  exact_mod_cast hi.le

end Root

namespace Root
open Tilt Mixed
variable {n b q m : ℕ} {K L : ℝ}

theorem residual_rise (hk : Bracket n b K) (hl : Bracket n b L) (hs : steep n b)
    (hf : 20*q*b ≤ 2*n) (he : K ≤ L) :
    exp (L-K) * termWeight n b K q ≤ termWeight n b L q := by
  let z := yStar b (X n b q) (J L q)
  have hj := (hk.room hf).1
  have hy := (hl.room hf).1
  have hb := hl.size
  have ht := tangent hj hy
  have hh := tilt_min (by omega : 2 ≤ b) hj (stationary hk hf) z
  have hz : exp 1 * J L q ≤ Tilt.Z b z := by
    have hu : J L q ≤ n := by
      have h50 : (50:ℝ) ≤ b := by exact_mod_cast hb
      have hi := mul_le_mul_of_nonneg_right h50 hl.pos.le
      unfold J
      linarith [hl.low,hl.pos,Nat.cast_nonneg (α := ℝ) q]
    exact (mul_le_mul_of_nonneg_left hu (exp_pos _).le).trans (lowerZ hb
      ((gap_eq (by omega : 2 ≤ b) (stationary hl hf)).le.trans
        (hl.room hf).2.2.2.2) hs)
  have ha := log_le_log (mul_pos (exp_pos _) hy) hz
  rw [log_mul (exp_pos _).ne' hy.ne',log_exp] at ha
  have hx := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr (show J K q ≤ J L q by unfold J;linarith))
  rw [termWeight,termWeight,← exp_add,exp_le_exp]
  have hv : L-K = J L q - J K q := by unfold J;ring
  rw [hv]
  unfold logWeight free at *
  dsimp only [z] at *
  linarith


theorem mixed_rise (hk : narrow n b K) (hl : narrow n b L) (hs : steep n b)
    (hm : 20*m*(b+1) ≤ n) (he : K ≤ L) (G : Graph n) :
    L-K ≤ mixed b m L G - mixed b m K G := by
  have hh : exp (L-K) * partition (mix b K m G) (seen G b) ≤ partition (mix b L m G) (seen G b) := by
    rw [as_sum,as_sum,mul_sum]
    apply sum_le_sum
    intro T _
    unfold mix
    rw [mul_sum]
    apply sum_le_sum
    intro U _
    unfold fixed
    split
    · rename_i h
      have ht := (Nat.mul_le_mul_right (b+1) (Nat.mul_le_mul_left 20 h.2.2.2.1)).trans hm
      have hn : n ≤ 2*remnant n b U.card := by
        unfold remnant;rw [Nat.mul_sub];apply Nat.le_sub_of_add_le;nlinarith
      have hs' : steep (remnant n b U.card) b := by
        apply le_trans _ hs
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)
      have hh := residual_rise (residual hk ht) (residual hl ht) hs' (le_trans h.2.1 hn)
        (sub_le_sub he le_rfl)
      rw [sub_sub_sub_cancel_right] at hh
      exact hh
    simp
  have hp := (mix_pack (b := b) (m := m) (K := K) G).positive (seen G b)
  have hz := log_le_log (mul_pos (exp_pos _) hp) hh
  rw [log_mul (exp_pos _).ne' hp.ne',log_exp] at hz
  exact le_sub_iff_add_le.mpr hz
end Root

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Root
open Tilt Mixed
variable {n b m : ℕ} {u j : ℕ → ℕ} {a : ℝ} (h : Peak u j a)

def low (n b : ℕ) := atGap n b (9/4)
def high (n b : ℕ) := atGap n b (7/2)

def trial (n b : ℕ) := large n b (low n b) ∪ excess_event n b (n/40:ℝ)

theorem fits_Icc (hn : 0 < n) (hb : 50 ≤ b) {K : ℝ}
    (hk : K ∈ Set.Icc (low n b) (high n b)) : narrow n b K := by
  have hh := narrow_gap hn hb (by norm_num : (2:ℝ) ≤ 9/4) (by norm_num)
  have he := narrow_gap hn hb (by norm_num : (2:ℝ) ≤ 7/2) (by norm_num)
  have ht : (50:ℝ) ≤ b := by exact_mod_cast hb
  exact ⟨⟨hb,hh.1.pos.trans_le hk.1,(mul_le_mul_of_nonneg_left hk.2 (by linarith)).trans he.1.low,
    hh.1.high.trans (mul_le_mul_of_nonneg_left hk.1 (by linarith))⟩,
    (mul_le_mul_of_nonneg_left hk.2 (by linarith)).trans he.2⟩

theorem signs (hn : 0 < n) (hb : 50 ≤ b) (hn' : 8*b ≤ n) (hm : 20*m*(b+1) ≤ n)
    (hl : (base n b (low n b) + overhead n b) / n < -1/20)
    (hh : 0 < base n b (high n b)/n) {G : Graph n} (hg : G ∉ trial n b) :
    mixed b m (low n b) G < 0 ∧ 0 < mixed b m (high n b) G := by
  have hp : 0 < (n:ℝ) := by positivity
  have he := sandwich (narrow_gap hn hb (by norm_num : (2:ℝ) ≤ 9/4) (by norm_num)) hn' hm G
  have hu := sandwich (narrow_gap hn hb (by norm_num : (2:ℝ) ≤ 7/2) (by norm_num)) hn' hm G
  rw [div_lt_iff₀ hp] at hl
  have hh' := (lt_div_iff₀ hp).mp hh
  rw [zero_mul] at hh'
  simp only [trial,large,excess_event,mem_union,mem_filter,mem_univ,true_and,not_or,not_le] at hg
  constructor
  · unfold low at *;linarith
  exact (hh'.trans_le (graph_base G)).trans_le hu.1

theorem root_exists (hn : 0 < n) (hb : 50 ≤ b) (hn' : 8*b ≤ n) (hm : 20*m*(b+1) ≤ n)
    {G : Graph n} (hh : mixed b m (low n b) G < 0 ∧ 0 < mixed b m (high n b) G) :
    ∃ K ∈ Set.Icc (low n b) (high n b), mixed b m K G = 0 := by
  have ht : (50:ℝ) ≤ b := by exact_mod_cast hb
  have he : low n b ≤ high n b :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith : 0 < (b:ℝ)-7/2) (by linarith)
  have hc : ContinuousOn (fun K => mixed b m K G) (Set.Icc (low n b) (high n b)) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨Tilt.slope n b,slope_nn _ _⟩) ?_).continuousOn
    intro x hx y hy
    rw [Real.dist_eq,Real.dist_eq,mul_comm]
    exact mixed_lipschitz (fits_Icc hn hb hx) (fits_Icc hn hb hy) hn' hm G
  exact intermediate_value_Icc he hc ⟨hh.1.le,hh.2.le⟩

end Root

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Root
open Tilt Mixed
variable {u j m : ℕ → ℕ} {a : ℝ} (h : Peak u j a)
include h

theorem next : OrderAt u (fun i => expected (u i) (j i+1)) (a-1) := by
  have ht := (tendsto_const_nhds (x := (1:ℝ))).sub h.little
  rw [sub_zero] at ht
  have hh := (OrderAt.base h.large).mul (OrderAt.times h.large zero_lt_one ht)
  have he := (h.amount.mul hh).div ((h.small.add (OrderAt.fixed h.large zero_lt_one) h.large).mul h.dyadic)
  norm_num at he
  rw [show a-1 = a+1-2 by ring]
  apply he.cong
  filter_upwards [h.lt] with i hi
  have hx := pred_count (Nat.succ_pos (j i)) hi
  rw [Nat.succ_sub_one,pow_succ,Nat.cast_succ,show (u i:ℝ)+1-(j i+1) = (u i:ℝ)-j i by ring] at hx
  rw [hx]
  have hu : (j i:ℝ) < u i := by exact_mod_cast hi
  have hp : 0 < (u i:ℝ)-j i := sub_pos.mpr hu
  have hn : 0 < (u i:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (j i)]
  field_simp

theorem trial_small (ha : a ≤ 4/3) :
    Tendsto (fun i => fraction (trial (u i) (j i))) atTop (𝓝 0) := by
  have hv := ((OrderAt.fixed h.large zero_lt_one).div
    ((OrderAt.base h.large).add (OrderAt.fixed h.large zero_lt_one) h.large)).zero h.large (by norm_num)
  have he := excess_small h (next h)
    ((OrderAt.base h.large).div (OrderAt.fixed h.large (by norm_num : (0:ℝ)<40))) (by linarith)
  have hh := hv.add he
  rw [zero_add] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · exact Eventually.of_forall fun _ => fraction_nonneg _
  filter_upwards [regular h (by norm_num : (2:ℝ) ≤ 9/4) (by norm_num),enough h] with i hi hj
  exact (union_bound (Subset.refl _)).trans (add_le_add (graph_tail
    (narrow_gap hi.1 hi.2.1 (by norm_num : (2:ℝ) ≤ 9/4) (by norm_num)).1 hj) le_rfl)

end Root

namespace Root
open Tilt Mixed
variable {u j m : ℕ → ℕ} {a : ℝ} (h : Peak u j a)
include h

theorem signs_eventual (ha : 1 ≤ a) (ha' : a ≤ 4/3) (hm : ∀ᶠ i in atTop, (m i)^2 ≤ u i) :
    ∀ᶠ i in atTop, ∀ G : Graph (u i), G ∉ trial (u i) (j i) →
      mixed (j i) (m i) (low (u i) (j i)) G < 0 ∧
        0 < mixed (j i) (m i) (high (u i) (j i)) G := by
  have he := (limit h (by norm_num : (2:ℝ) ≤ 9/4) (by norm_num)).add (toll_small h)
  rw [add_zero] at he
  have hl : -1 + (9/4+a-1)/(2/log 2) < -1/20 := by
    rw [div_div_eq_mul_div]
    nlinarith [Real.log_two_lt_d9,base_pos]
  have hu : 0 < -1 + (7/2+a-1)/(2/log 2) := by
    rw [div_div_eq_mul_div]
    nlinarith [Real.log_two_gt_d9,base_pos]
  filter_upwards [mix_sizes h (smaller_cutoff h hm),he.eventually (gt_mem_nhds hl),
    (limit h (by norm_num : (2:ℝ) ≤ 7/2) (by norm_num)).eventually (lt_mem_nhds hu)]
    with i hi hx hy
  intro G hG
  apply signs hi.1 hi.2.1 hi.2.2.1 hi.2.2.2 _ hy hG
  rw [add_div]
  exact hx

end Root

namespace Root
open Tilt Mixed
variable {n b m : ℕ}

def root (b m : ℕ) (G : Graph n) :=
  if h : ∃ K ∈ Set.Icc (low n b) (high n b), mixed b m K G = 0 then h.choose else 0

def valid (b m : ℕ) (G : Graph n) :=
  root b m G ∈ Set.Icc (low n b) (high n b) ∧ mixed b m (root b m G) G = 0 ∧
  ∀ L, narrow n b L → mixed b m L G = 0 → L = root b m G

def invalid (n b m : ℕ) := univ.filter (fun G : Graph n => ¬valid b m G)

theorem unique (hn : 0 < n) (hb : 50 ≤ b) (hn' : 8*b ≤ n) (hm : 20*m*(b+1) ≤ n)
    (hs : steep n b) {G : Graph n}
    (hh : mixed b m (low n b) G < 0 ∧ 0 < mixed b m (high n b) G) : valid b m G := by
  have he := root_exists hn hb hn' hm hh
  have hx : root b m G ∈ Set.Icc (low n b) (high n b) ∧ mixed b m (root b m G) G = 0 := by
    rw [root,dite_eq_left he]
    exact he.choose_spec
  refine ⟨hx.1,hx.2,?_⟩
  intro L hl hL
  have hk := fits_Icc hn hb hx.1
  rcases le_total L (root b m G) with h|h
  · linarith [mixed_rise hl hk hs hm h G,hx.2]
  linarith [mixed_rise hk hl hs hm h G,hx.2]

variable {u j r : ℕ → ℕ} {a : ℝ} (h : Peak u j a)
include h
theorem located (ha : 1 ≤ a) (ha' : a ≤ 4/3) (hm : ∀ᶠ i in atTop, (r i)^2 ≤ u i) :
    Tendsto (fun i => fraction (invalid (u i) (j i) (r i))) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (trial_small h ha')
  · exact Eventually.of_forall fun _ => fraction_nonneg _
  filter_upwards [mix_sizes h (smaller_cutoff h hm),signs_eventual h ha ha' hm,
    eventual_steep h] with i hi hd hs
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro G hG
  by_contra hg
  exact (mem_filter.mp hG).2 (unique hi.1 hi.2.1 hi.2.2.1 hi.2.2.2 hs (hd G hg))

end Root
#print axioms Response.Zigzag.Replica.Root.located

namespace Root
open Tilt Mixed
variable {n b m : ℕ}

theorem empty_mix (K : ℝ) (G : Graph n) : mixed b 0 K G = F b K G := by
  have he : mix b K 0 G = weight K := by
    funext T
    rw [mix,sum_eq_single_of_mem ∅ (by simp)]
    · simp [fixed,weight,allowed,apart,used,remnant]
    intro U _ hu
    have hh : ¬U.card ≤ 0 := by simp [hu]
    rw [fixed,ite_eq_right (fun h => hh h.2.2.2.1)]
  unfold mixed totalLog F readout
  rw [he]

def error (n b m : ℕ) (r : ℝ) := univ.filter (fun G : Graph n => r < |(chi G:ℝ)-root b m G|)

variable {u j r : ℕ → ℕ} {a : ℝ} (h : Peak u j a)

def Comparison (u j r : ℕ → ℕ) (a : ℝ) :=
  ∃ v : ℝ, v < 1-a/2 ∧ Tendsto (fun i => fraction
    (error (u i) (j i) (r i) ((u i:ℝ)^v))) atTop (𝓝 0)

include h
theorem transfer (ha : 1 ≤ a) (ha' : a ≤ 4/3) (hm : ∀ᶠ i in atTop, (r i)^2 ≤ u i)
    (hc : Comparison u j r a) : MixedComparison u j r a := by
  obtain ⟨v,hv,he⟩ := hc
  have hh := (located h ha ha' hm).add he
  rw [zero_add] at hh
  refine ⟨v,hv,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => fraction_nonneg _) ?_⟩
  filter_upwards [mix_sizes h (smaller_cutoff h hm)] with i hi
  apply union_bound
  intro G hG
  by_contra hn
  simp only [mem_union,invalid,error,mem_filter,mem_univ,true_and,not_or,not_not,not_lt] at hn
  apply (mem_filter.mp hG).2
  exact ⟨_,fits_Icc hi.1 hi.2.1 hn.1.1,by rw [hn.1.2.1,abs_zero];positivity,hn.2⟩

omit h in
theorem endpoint (h : Peak u j) (hc : Comparison u j (fun _ => 0) 1) : Tilt.Comparison u j := by
  obtain ⟨v,hv,he⟩ := transfer h le_rfl (by norm_num) (Eventually.of_forall fun _ => by simp) hc
  refine ⟨v,by linarith,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => fraction_nonneg _) ?_⟩
  filter_upwards with i
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro G hG
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rintro ⟨K,hk,hm,hc⟩
  apply (mem_filter.mp hG).2
  rw [empty_mix] at hm
  exact ⟨K,hk.1,hm,hc⟩
end Root

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Root
open Tilt Mixed
variable {n b m : ℕ} {u j r : ℕ → ℕ} {a l g δ : ℝ} (h : Peak u j a)

def gapLimit (a : ℝ) := 2/log 2 + 1 - a

def errorSet (n b m : ℕ) (a δ : ℝ) :=
  univ.filter (fun G : Graph n => δ ≤ |b - (n:ℝ)/root b m G - gapLimit a|)

theorem between (hn : 0 < n) (hb : 50 ≤ b) (hm : 20*m*(b+1) ≤ n) (hs : steep n b)
    {G : Graph n} (hv : valid b m G) (hl : 2 ≤ l) (hg : g ≤ 4) (hx : l ≤ g)
    (he : mixed b m (atGap n b l) G < 0) (hy : 0 < mixed b m (atGap n b g) G) :
    l < b - (n:ℝ)/root b m G ∧ b - (n:ℝ)/root b m G < g := by
  have hk := fits_Icc hn hb hv.1
  have hh : (50:ℝ) ≤ b := by exact_mod_cast hb
  have h₁ : atGap n b l < root b m G := by
    by_contra! h
    linarith [mixed_rise hk (narrow_gap hn hb hl (hx.trans hg)) hs hm h G,hv.2.1]
  have h₂ : root b m G < atGap n b g := by
    by_contra! h
    linarith [mixed_rise (narrow_gap hn hb (hl.trans hx) hg) hk hs hm h G,hv.2.1]
  rw [atGap,div_lt_iff₀ (by linarith : 0 < (b:ℝ)-l)] at h₁
  rw [atGap,lt_div_iff₀ (by linarith : 0 < (b:ℝ)-g)] at h₂
  rw [lt_sub_comm,sub_lt_comm,div_lt_iff₀ hk.1.pos,lt_div_iff₀ hk.1.pos]
  constructor <;> linarith

include h
theorem gap_window (ha : 1 ≤ a) (ha' : a ≤ 4/3) (hm : ∀ᶠ i in atTop, (r i)^2 ≤ u i)
    (hd : 0 < δ) :
    Tendsto (fun i => fraction (errorSet (u i) (j i) (r i) a δ)) atTop (𝓝 0) := by
  let e := min δ (1/8)
  let l := gapLimit a-e
  let g := gapLimit a+e
  let v := e/(2*(2/log 2))
  have he : 0 < e := lt_min hd (by norm_num)
  have he' : e ≤ 1/8 := min_le_right _ _
  have hx : 2.8 < 2/log 2 := (lt_div_iff₀ base_pos).mpr (by linarith [Real.log_two_lt_d9])
  have hy : 2/log 2 < 3 := (div_lt_iff₀ base_pos).mpr (by linarith [Real.log_two_gt_d9])
  have hl : 2 ≤ l := by unfold l gapLimit; linarith
  have hg : g ≤ 4 := by unfold g gapLimit; linarith
  have hu : l ≤ g := by unfold l g; linarith
  have hv : 0 < v := by unfold v;have := base_pos;positivity
  have h₁ := (limit h hl (hu.trans hg)).add (toll_small h)
  have h₂ := limit h (hl.trans hu) hg
  rw [show -1+(l+a-1)/(2/log 2)+0 = -(2*v) by unfold l gapLimit v;field_simp;ring] at h₁
  rw [show -1+(g+a-1)/(2/log 2) = 2*v by unfold g gapLimit v;field_simp;ring] at h₂
  have hh := excess_small h (next h)
    ((OrderAt.fixed h.large hv).mul (OrderAt.base h.large)) (by linarith)
  have ht := ((OrderAt.fixed h.large zero_lt_one).div
    ((OrderAt.base h.large).add (OrderAt.fixed h.large zero_lt_one) h.large)).zero h.large (by norm_num)
  have hz := (located h ha ha' hm).add (ht.add hh)
  rw [zero_add,zero_add] at hz
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
  · exact Eventually.of_forall fun _ => fraction_nonneg _
  filter_upwards [mix_sizes h (smaller_cutoff h hm),eventual_steep h,enough h,
    h₁.eventually (gt_mem_nhds (by linarith : -(2*v) < -v)),
    h₂.eventually (lt_mem_nhds (by linarith : 0 < 2*v))] with i hi hs hn hL hH
  have hp : (0:ℝ) < u i := by exact_mod_cast hi.1
  have hkl := narrow_gap hi.1 hi.2.1 hl (hu.trans hg)
  have hkg := narrow_gap hi.1 hi.2.1 (hl.trans hu) hg
  apply le_trans _ (add_le_add le_rfl ((union_bound (Subset.refl _)).trans
    (add_le_add (graph_tail hkl.1 hn) le_rfl)))
  apply union_bound
  intro G hG
  by_contra ht'
  simp only [mem_union,mem_filter,mem_univ,true_and,invalid,large,excess_event,not_or,
    not_not,not_le] at ht'
  rw [← add_div,div_lt_iff₀ hp] at hL
  rw [lt_div_iff₀ hp] at hH
  have hlow := sandwich hkl hi.2.2.1 hi.2.2.2 G
  have hhigh := sandwich hkg hi.2.2.1 hi.2.2.2 G
  have hb := between hi.1 hi.2.1 hi.2.2.2 hs ht'.1 hl hg hu (by linarith)
    (by linarith [graph_base (K := atGap (u i) (j i) g) (b := j i) G])
  have hw : e ≤ δ := min_le_left _ _
  unfold l g at hb
  apply (not_lt.mpr (mem_filter.mp hG).2)
  rw [abs_lt]
  constructor <;> linarith
end Root
#print axioms Response.Zigzag.Replica.Root.gap_window

end Response.Zigzag.Replica
end
