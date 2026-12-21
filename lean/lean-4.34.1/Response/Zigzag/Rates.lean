module

public import Response.Zigzag.Cover
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Cover
open Residue
variable {n b q : ℕ}

def weight (n b q : ℕ) :=
  expected n b * ((b+1).choose q:ℝ)^2 * (2:ℝ)^(q.choose 2) / n.choose q

def endRate (n b : ℕ) := (b+1:ℝ)^2 * 4 * exp 3 / n
def midRate (n b : ℕ) := (b+1:ℝ)^2 * 2^((b:ℝ)/10) * exp 3 / n
def nearRate (n b : ℕ) := (b+1:ℝ)^2 * n / (2:ℝ)^((b:ℝ)-51)
def farRate (n b : ℕ) := (b+1:ℝ)^2 * n / (2:ℝ)^(3*(b:ℝ)/5-1/2)

theorem weight_nn (n b q : ℕ) : 0 ≤ weight n b q := by unfold weight expected; positivity

theorem upper (hn : b < n) (hq : q ≤ b) {z : ℝ} (_hz : 0 ≤ z)
    (ht : (2:ℝ)^(q.choose 2) ≤ z^q) :
    exp (3*q) * weight n b q ≤ expected n b * ((b+1:ℝ)^2*z*exp 3/n)^q := by
  have hn' : 0 < n := by omega
  have hc : ((b+1).choose q:ℝ)^2*n^q ≤ (n.choose q:ℝ)*((b+1:ℝ)^2)^q := by
    have he := choose_ratio n (b+1) q hn
    have hh := Nat.choose_le_pow (b+1) q
    exact_mod_cast (show ((b+1).choose q)^2*n^q ≤ (n.choose q)*((b+1)^2)^q by
      rw [sq,pow_right_comm,sq]
      nlinarith [Nat.mul_le_mul_left ((b+1).choose q) he,
        Nat.mul_le_mul_right (n.choose q * (b+1)^q) hh])
  have hp := Nat.choose_pos (hq.trans hn.le)
  have he : 0 ≤ expected n b := by unfold expected; positivity
  have hh := mul_le_mul hc ht (by positivity) (by positivity)
  rw [weight,div_pow,mul_pow,mul_pow,← exp_natCast_mul,mul_comm (3:ℝ)]
  field_simp
  linarith [mul_le_mul_of_nonneg_left hh he]

theorem lower (hn : b ≤ n) (hq : q ≤ b) {z : ℝ} (hz : 0 < z)
    (ht : (2:ℝ)^(q.choose 2)*z^(b-q) ≤ 2^(b.choose 2)) :
    weight n b q ≤ (b+1:ℝ)^2 * ((b+1:ℝ)^2*n/z)^(b-q) := by
  have hc : (n.choose b:ℝ) ≤ (n.choose q:ℝ)*n^(b-q) := by
    have hh := Nat.choose_mul (n := n) hq
    have hx : 1 ≤ b.choose q := Nat.choose_pos hq
    exact_mod_cast (show n.choose b ≤ n.choose q*n^(b-q) from
      (Nat.le_mul_of_pos_right _ hx).trans (hh.trans_le (Nat.mul_le_mul_left _
        ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)))))
  have he : ((b+1).choose q:ℝ) ≤ (b+1:ℝ)*(b+1:ℝ)^(b-q) := by
    have hh := Nat.choose_le_pow (b+1) (b+1-q)
    rw [Nat.choose_symm (by omega : q ≤ b+1),Nat.succ_sub hq,pow_succ'] at hh
    exact_mod_cast hh
  have hp := Nat.choose_pos (hq.trans hn)
  have hh := mul_le_mul (mul_le_mul hc (pow_le_pow_left₀ (by positivity) he 2)
    (by positivity) (by positivity)) ht (by positivity) (by positivity)
  rw [weight,expected,div_pow,mul_pow,pow_right_comm (b+1:ℝ)]
  field_simp
  linarith

end Cover
namespace Cover
variable {n b q : ℕ}

theorem early (hn : b < n) (hq : q ≤ b) (h : q ≤ 4) :
    exp (3*q) * weight n b q ≤ expected n b * endRate n b ^ q := by
  apply upper hn hq (by norm_num : (0:ℝ) ≤ 4)
  rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  interval_cases q <;> decide

theorem middle (hn : b < n) (h : 5*q ≤ b) :
    exp (3*q) * weight n b q ≤ expected n b * midRate n b ^ q := by
  apply upper hn (by omega : q ≤ b) (by positivity : 0 ≤ (2:ℝ)^((b:ℝ)/10))
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
  have he : 5*(q:ℝ) ≤ b := by exact_mod_cast h
  rw [Nat.cast_choose_two]
  nlinarith

theorem outer (hn : b ≤ n) (hq : q ≤ b) (h : b ≤ 5*q) :
    weight n b q ≤ (b+1:ℝ)^2 * farRate n b ^ (b-q) := by
  apply lower hn hq (by positivity : 0 < (2:ℝ)^(3*(b:ℝ)/5-1/2))
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_natCast (2:ℝ) (q.choose 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2),← Real.rpow_natCast (2:ℝ) (b.choose 2)]
  have hj : (q:ℝ) ≤ b := by exact_mod_cast hq
  have he : (b:ℝ) ≤ 5*q := by exact_mod_cast h
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
  rw [Nat.cast_choose_two,Nat.cast_choose_two,Nat.cast_sub hq]
  nlinarith [mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr he)]

theorem late (hn : b ≤ n) (hq : q ≤ b) (h : b ≤ q+100) :
    weight n b q ≤ (b+1:ℝ)^2 * nearRate n b ^ (b-q) := by
  apply lower hn hq (by positivity : 0 < (2:ℝ)^((b:ℝ)-51))
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_natCast (2:ℝ) (q.choose 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2),← Real.rpow_natCast (2:ℝ) (b.choose 2)]
  have hj : (q:ℝ) ≤ b := by exact_mod_cast hq
  have he : (b:ℝ) ≤ q+100 := by exact_mod_cast h
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
  rw [Nat.cast_choose_two,Nat.cast_choose_two,Nat.cast_sub hq]
  nlinarith [mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr he)]

end Cover

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Cover
variable {n b q k d : ℕ} {l h : ℝ}

structure Good (n b : ℕ) : Prop where
  size : b < n
  endSmall : endRate n b ≤ 1
  midSmall : midRate n b ≤ 1
  nearSmall : nearRate n b ≤ 1
  farSmall : farRate n b ≤ 1

def bill (n b k d : ℕ) (l : ℝ) :=
  expected n b * (endRate n b ^ k + midRate n b ^ 4) + (b+1:ℝ)^2 *
    (exp (l*b) * nearRate n b ^ d + exp (3*b) * (nearRate n b ^ 20 + farRate n b ^ 100))

theorem bill_nn (n b k d : ℕ) (l : ℝ) : 0 ≤ bill n b k d l := by
  unfold bill expected endRate midRate nearRate farRate;positivity

theorem estimate (g : Good n b) (hl : 0 ≤ l) (hl' : l ≤ 3) (hh : h ≤ 3)
    (hk : k ≤ q) (hq : q+d ≤ b) :
    exp ((if b-19 ≤ q then l else h)*q) * weight n b q ≤ bill n b k d l := by
  have ha : 0 ≤ endRate n b := by unfold endRate;positivity
  have hm : 0 ≤ midRate n b := by unfold midRate;positivity
  have hc : 0 ≤ nearRate n b := by unfold nearRate;positivity
  have hf : 0 ≤ farRate n b := by unfold farRate;positivity
  have he : 0 ≤ expected n b := by unfold expected;positivity
  have hu : (if b-19 ≤ q then l else h) ≤ 3 := by split <;> assumption
  have ht := mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) q))) (weight_nn n b q)
  have ht' := ht.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (show q ≤ b by omega)) (by norm_num : (0:ℝ)≤3)))
    (weight_nn n b q))
  unfold bill
  rcases le_total (5*q) b with hx|hx
  · refine le_trans ht (le_trans ?_ (le_add_of_nonneg_right (by positivity)))
    by_cases hq' : q ≤ 4
    · exact (early g.size (by omega : q ≤ b) hq').trans (mul_le_mul_of_nonneg_left
        ((pow_le_pow_of_le_one ha g.endSmall hk).trans (le_add_of_nonneg_right (by positivity))) he)
    exact (middle g.size hx).trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_of_le_one hm g.midSmall (by omega : 4 ≤ q)).trans
        (le_add_of_nonneg_left (by positivity))) he)
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  by_cases hn : b ≤ q+100
  · have hb := late g.size.le (by omega : q ≤ b) hn
    by_cases hs : b-19 ≤ q
    · rw [ite_eq_left hs]
      refine le_trans (mul_le_mul
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega : q ≤ b)) hl))
        hb (weight_nn _ _ _) (exp_pos _).le) ?_
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact le_trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hc g.nearSmall (by omega : d ≤ b-q)) (exp_pos _).le)
        (le_add_of_nonneg_right (by positivity))
    refine ht'.trans ((mul_le_mul_of_nonneg_left hb (exp_pos _).le).trans ?_)
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans _ (le_add_of_nonneg_left (by positivity))
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_of_le_one hc g.nearSmall (by omega : 20 ≤ b-q)).trans
        (le_add_of_nonneg_right (by positivity))) (exp_pos _).le
  refine ht'.trans ((mul_le_mul_of_nonneg_left
    (outer g.size.le (by omega : q ≤ b) hx) (exp_pos _).le).trans ?_)
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (le_add_of_nonneg_left (by positivity))
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_of_le_one hf g.farSmall (by omega : 100 ≤ b-q)).trans
      (le_add_of_nonneg_left (by positivity))) (exp_pos _).le

end Cover

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Cover
variable {u b : ℕ → ℕ} {a : ℝ} (h : Peak u b a)
include h

theorem end_rate : OrderAt u (fun i => endRate (u i) (b i)) (-1) := by
  have hh := ((((h.small.add (OrderAt.fixed h.large zero_lt_one) h.large).nat 2).mul
    (OrderAt.fixed h.large (by norm_num : (0:ℝ) < 4))).mul
    (OrderAt.fixed h.large (exp_pos 3))).div (OrderAt.base h.large)
  norm_num at hh
  exact hh

theorem mid_rate : OrderAt u (fun i => midRate (u i) (b i)) (-(4/5)) := by
  have hh := ((((h.small.add (OrderAt.fixed h.large zero_lt_one) h.large).nat 2).mul
    (h.dyadic.power (1/10))).mul (OrderAt.fixed h.large (exp_pos 3))).div (OrderAt.base h.large)
  norm_num at hh
  apply hh.cong
  filter_upwards with i
  rw [midRate,← Real.rpow_natCast (2:ℝ) (b i),← rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  ring_nf

theorem near_rate : OrderAt u (fun i => nearRate (u i) (b i)) (-1) := by
  have he := h.dyadic.div (OrderAt.fixed h.large (show 0 < (2:ℝ)^(51:ℝ) by positivity))
  have hh := (((h.small.add (OrderAt.fixed h.large zero_lt_one) h.large).nat 2).mul
    (OrderAt.base h.large)).div he
  simp only [max_self,Nat.cast_ofNat,mul_zero,zero_add,sub_zero] at hh
  rw [show (-1:ℝ) = 1-2 by ring]
  apply hh.cong
  filter_upwards with i
  rw [nearRate,Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_natCast]

theorem far_rate : OrderAt u (fun i => farRate (u i) (b i)) (-(1/5)) := by
  have he := (h.dyadic.power (3/5)).div (OrderAt.fixed h.large
    (show 0 < (2:ℝ)^((1:ℝ)/2) by positivity))
  have hh := (((h.small.add (OrderAt.fixed h.large zero_lt_one) h.large).nat 2).mul
    (OrderAt.base h.large)).div he
  norm_num at hh
  apply hh.cong
  filter_upwards with i
  rw [farRate,Real.rpow_sub (by norm_num : (0:ℝ)<2),
    show 3*(b i:ℝ)/5 = (b i:ℝ)*(3/5) by ring,
    Real.rpow_mul (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]

theorem starts : ∀ᶠ i in atTop, Good (u i) (b i) := by
  have ho := OrderAt.fixed h.large zero_lt_one
  filter_upwards [h.lt,(end_rate h).smaller ho h.large (by norm_num),
    (mid_rate h).smaller ho h.large (by norm_num),(near_rate h).smaller ho h.large (by norm_num),
    (far_rate h).smaller ho h.large (by norm_num)] with i hi ha hb hc hd
  exact ⟨hi,ha.le,hb.le,hc.le,hd.le⟩

theorem exp_rate (c : ℝ) :
    OrderAt u (fun i => exp (c*b i)) (c*(2/log 2)) := by
  refine ⟨Eventually.of_forall fun _ => exp_pos _,?_⟩
  simpa only [log_exp,mul_div_assoc] using h.size.const_mul c

end Cover
namespace Cover
variable {u b : ℕ → ℕ} {a : ℝ} (h : Peak u b a)

include h
theorem bill_rate {k d : ℕ} {l : ℝ} (hk : k ≤ 3) (hd : d ≤ 2) (hl : 0 ≤ l) :
    OrderAt u (fun i => bill (u i) (b i) k d l) (max (a-k) (l*(2/log 2)-d)) := by
  have he := h.amount.mul (((end_rate h).nat k).add ((mid_rate h).nat 4) h.large)
  have hc := (exp_rate h l).mul ((near_rate h).nat d)
  have hf := (exp_rate h 3).mul (((near_rate h).nat 20).add ((far_rate h).nat 100) h.large)
  have hh := he.add (((h.small.add (OrderAt.fixed h.large zero_lt_one) h.large).nat 2).mul
    (hc.add hf h.large)) h.large
  have hk' : (k:ℝ) ≤ 3 := by exact_mod_cast hk
  have hd' : (d:ℝ) ≤ 2 := by exact_mod_cast hd
  have hu : 2/log 2 < 3 := (div_lt_iff₀ base_pos).mpr (by linarith [Real.log_two_gt_d9])
  have hs : 0 ≤ l*(2/log 2) := mul_nonneg hl (div_nonneg (by norm_num) base_pos.le)
  push_cast at hh
  rw [max_self,mul_zero,zero_add,max_eq_left (show k*(-1:ℝ) ≥ 4*(-(4/5:ℝ)) by linarith),
    max_eq_left (show (20:ℝ)* -1 ≥ 100*(-(1/5:ℝ)) by linarith),
    max_eq_left (show l*(2/log 2)+d*(-1:ℝ) ≥ 3*(2/log 2)+20*(-1:ℝ) by linarith)] at hh
  simpa only [bill,mul_neg_one,sub_eq_add_neg] using hh

end Cover
#print axioms Cover.estimate
#print axioms Cover.bill_rate
namespace Cover
open Residue
variable {n b q k : ℕ}

def menu (n b : ℕ) :=
  powersetCard b (univ : Block n) ∪ powersetCard (b+1) (univ : Block n)

def pay (c : ℝ) (U : Block n) := c / 2^(U.card.choose 2)

theorem slice (T : Block n) (hb : T.card ≤ b) (c : ℝ) :
    (n.choose T.card:ℝ) * intensity (powersetCard b (univ : Block n)) (pay c) T =
      c * expected n b * b.choose T.card := by
  have he (U) (hu : U ∈ labels (powersetCard b (univ : Block n)) T) :
      pay c U = c / (2:ℝ)^(b.choose 2) := by
    rw [pay,(mem_powersetCard.mp (mem_filter.mp hu).1).2]
  rw [intensity,sum_congr rfl he,sum_const,labels,extend,ite_eq_left hb,mul_one,nsmul_eq_mul,expected]
  have hx := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul (n := n) hb)
  push_cast at hx
  field_simp
  linarith [congrArg (fun z : ℝ => z*c) hx]

theorem intensity_bound (T : Block n) (hb : T.card ≤ b) {c : ℝ} (hc : 0 ≤ c)
    (he : expected n (b+1) ≤ expected n b) :
    (n.choose T.card:ℝ) * intensity (menu n b) (pay c) T ≤
      2*c * expected n b * (b+1).choose T.card := by
  have hn : 0 ≤ expected n b := by unfold expected; positivity
  have he' : Disjoint (labels (powersetCard b (univ : Block n)) T)
      (labels (powersetCard (b+1) (univ : Block n)) T) := by
    apply disjoint_left.mpr
    intro U h h'
    have := (mem_powersetCard.mp (mem_filter.mp h).1).2
    have := (mem_powersetCard.mp (mem_filter.mp h').1).2
    omega
  have hx : labels (menu n b) T =
      labels (powersetCard b (univ : Block n)) T ∪ labels (powersetCard (b+1) (univ : Block n)) T := by
    unfold menu labels
    rw [filter_union]
  rw [intensity,hx,sum_union he',mul_add]
  have h1 := slice T hb c
  have h2 := slice T (Nat.le_succ_of_le hb) c
  unfold intensity at h1 h2
  rw [h1,h2]
  have hs : (b.choose T.card:ℝ) ≤ (b+1).choose T.card :=
    Nat.cast_le.mpr (Nat.choose_mono _ (Nat.le_succ _))
  linarith [mul_le_mul_of_nonneg_left hs (mul_nonneg hc hn),
    mul_le_mul_of_nonneg_left he
      (show 0 ≤ c * ((b+1).choose T.card:ℝ) by positivity)]

end Cover

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Cover
open Residue
variable {n b q k d : ℕ} {l h c : ℝ} {J : Block n}

def intensityCost (n b : ℕ) (l h c : ℝ) (T : Block n) :=
  activity b l h T * intensity (menu n b) (pay c) T

theorem point (g : Good n b) (hl : 0 ≤ l) (hl' : l ≤ 3) (hh : h ≤ 3)
    (hc : 0 ≤ c) (he : expected n (b+1) ≤ expected n b)
    {T : Block n} (hk : k ≤ T.card) (hq : T.card+d ≤ b) :
    ((b+1).choose T.card:ℝ) * intensityCost n b l h c T ≤ 2*c * bill n b k d l := by
  let z := exp (fee b l h T*T.card)
  have hh' : T.card ≤ b := by omega
  have hn := Nat.choose_pos (hh'.trans g.size.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (estimate g hl hl' hh hk hq) (by positivity))
  change ((b+1).choose T.card:ℝ) * (z * 2^(T.card.choose 2) * _) ≤ 2*c*(z*weight n b T.card)
  have ht := intensity_bound T hh' hc he
  rw [weight]
  field_simp
  linarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ z*((b+1).choose T.card:ℝ))]

theorem truncated (g : Good n b) (hl : 0 ≤ l) (hl' : l ≤ 3) (hh : h ≤ 3)
    (hc : 0 ≤ c) (he : expected n (b+1) ≤ expected n b)
    (hj : J.card ≤ b+1) (d : ℕ) (k : ℕ) :
    ∑ T ∈ J.powerset with k ≤ T.card ∧ T.card+d ≤ b, intensityCost n b l h c T ≤
      (b+1:ℝ) * (2*c * bill n b k d l) := by
  let U := J.powerset.filter (fun T => k ≤ T.card ∧ T.card+d ≤ b)
  let f := intensityCost n b l h c
  have hn (T) : 0 ≤ f T := by
    unfold f intensityCost
    exact mul_nonneg (by unfold activity; positivity)
      (sum_nonneg fun _ _ => by unfold pay;positivity)
  have he' : ∀ T ∈ U, T.card ∈ range (b+1) := by
    intro T ht
    have := (mem_filter.mp ht).2.2
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to he']
  have hb : (b+1:ℝ) = ((range (b+1)).card:ℝ) := by simp
  rw [hb,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  let R := U.filter (fun T => T.card = i)
  by_cases hh' : R.Nonempty
  · obtain ⟨T,ht⟩ := exists_max_image R f hh'
    have hR : R ⊆ powersetCard i J := fun _ hT =>
      mem_powersetCard.mpr ⟨mem_powerset.mp (mem_filter.mp (mem_filter.mp hT).1).1,(mem_filter.mp hT).2⟩
    obtain ⟨hU,hT⟩ := mem_filter.mp ht.1
    have hj' := (mem_filter.mp hU).2.2
    refine le_trans (sum_le_sum ht.2) ?_
    rw [sum_const,nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (hn T))
      (point g hl hl' hh hc he (mem_filter.mp hU).2.1 (by omega : T.card+d ≤ b))
    rw [Nat.cast_le,hT]
    exact (card_le_card hR).trans ((card_powersetCard _ _).trans_le (Nat.choose_mono _ hj))
  change ∑ T ∈ R, f T ≤ _
  rw [not_nonempty_iff_eq_empty.mp hh',sum_empty]
  exact mul_nonneg (by positivity) (bill_nn _ _ _ _ _)

theorem sum_bound (g : Good n b) (hl : 0 ≤ l) (hl' : l ≤ 3) (hh : h ≤ 3)
    (hc : 0 ≤ c) (he : expected n (b+1) ≤ expected n b)
    (hj : J.card ≤ b+1) (hd : J.card+d ≤ b) (k : ℕ) :
    ∑ T ∈ J.powerset with k ≤ T.card, intensityCost n b l h c T ≤
      (b+1:ℝ) * (2*c * bill n b k d l) := by
  refine le_trans ?_ (truncated g hl hl' hh hc he hj d k)
  apply sum_le_sum_of_subset_of_nonneg
  · intro T ht
    have := card_le_card (mem_powerset.mp (mem_filter.mp ht).1)
    exact mem_filter.mpr ⟨(mem_filter.mp ht).1,(mem_filter.mp ht).2,by omega⟩
  intro T _ _
  unfold intensityCost
  exact mul_nonneg (by unfold activity; positivity)
    (sum_nonneg fun _ _ => by unfold pay;positivity)

end Cover
#print axioms Cover.sum_bound
