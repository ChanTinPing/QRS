module

public import Response.Zigzag.SharpRate
public import Response.Zigzag.Pay
public import Response.Zigzag.Options
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

open Sharp
variable {n b j : ℕ}

def tip (n b : ℕ) := b * (n:ℝ) / (2:ℝ)^((b:ℝ)-3)
def base (n b : ℕ) := (b:ℝ)^2 * 2 / ((n+1-b:ℕ):ℝ)

theorem tip_bound (s : Label n b) (hj : j ≤ b) (hg : b ≤ j + 5) :
    ((slice s j).card:ℝ) * 2^(j.choose 2) ≤ tip n b ^ (b-j) * 2^(b.choose 2) := by
  have h : ((slice s j).card:ℝ) ≤ ((b:ℝ)*n)^(b-j) := by exact_mod_cast close s hj
  apply le_trans (mul_le_mul_of_nonneg_right h (by positivity))
  rw [tip,div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_natCast (2:ℝ) (j.choose 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2),← Real.rpow_natCast (2:ℝ) (b.choose 2)]
  have hj' : (j:ℝ) ≤ b := by exact_mod_cast hj
  have hg' : (b:ℝ) ≤ j+5 := by exact_mod_cast hg
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
  rw [Nat.cast_choose_two,Nat.cast_choose_two,Nat.cast_sub hj]
  nlinarith [mul_nonneg (sub_nonneg.mpr hj') (sub_nonneg.mpr hg')]

theorem base_bound (s : Label n b) (hj : j ≤ b) (hg : j ≤ 3)
    (hn : b ≤ n) :
    ((slice s j).card:ℝ) * 2^(j.choose 2) ≤ (n.choose b:ℝ) * base n b ^ j := by
  have hk : 0 < ((n+1-b:ℕ):ℝ) := by exact_mod_cast (show 0 < n+1-b by omega)
  have h : ((slice s j).card:ℝ) * ((n+1-b:ℕ):ℝ)^j ≤ (n.choose b:ℝ) * ((b:ℝ)^2)^j := by
    exact_mod_cast (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (show n+1-b ≤ n+1-j by omega) j)).trans (far s (by omega : j ≤ b))
  have ht : (2:ℝ)^(j.choose 2) ≤ (2:ℝ)^j := by
    rw [← Real.rpow_natCast,← Real.rpow_natCast (2:ℝ) j]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    have hg' : (j:ℝ) ≤ 3 := by exact_mod_cast hg
    rw [Nat.cast_choose_two]
    nlinarith
  apply le_trans (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [base,div_pow,mul_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  rw [mul_right_comm,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem far_three (s : Label n b) (hj : 3 ≤ j) (hg : 5*j ≤ b)
    (hn : b ≤ n) (hr : Sharp.ratio n b ≤ 1) :
    ((slice s j).card:ℝ) * 2^(j.choose 2) ≤ (n.choose b:ℝ) * Sharp.ratio n b ^ 3 := by
  have hk : 0 < ((n+1-b:ℕ):ℝ) := by exact_mod_cast (show 0 < n+1-b by omega)
  have h : ((slice s j).card:ℝ) * ((n+1-b:ℕ):ℝ)^j ≤ (n.choose b:ℝ) * ((b:ℝ)^2)^j := by
    exact_mod_cast (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (show n+1-b ≤ n+1-j by omega) j)).trans (far s (by omega : j ≤ b))
  have ht : (2:ℝ)^(j.choose 2) ≤ ((2:ℝ)^((b:ℝ)/10))^j := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    have hg' : 5*(j:ℝ) ≤ b := by exact_mod_cast hg
    rw [Nat.cast_choose_two]
    nlinarith
  have hr' : 0 ≤ Sharp.ratio n b := by unfold Sharp.ratio; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr' hr hj)
    (Nat.cast_nonneg (α := ℝ) (n.choose b)))
  apply le_trans (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [Sharp.ratio,div_pow,mul_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  rw [mul_right_comm,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (by positivity)


end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

variable {n b : ℕ}

def inner (n b : ℕ) := tip n b + Sharp.tail n b ^ 5
def outer (n b : ℕ) := base n b ^ 2 + Sharp.ratio n b ^ 3
def per (n b : ℕ) := inner n b * 2^(b.choose 2) + (n.choose b:ℝ) * outer n b

theorem row (s : Label n b) (hn : b ≤ n) (hr : Sharp.ratio n b ≤ 1)
    (hc : Sharp.tail n b ≤ 1) (hd : tip n b ≤ 1) :
    (∑ t, if s = t then 0 else overlap s t) ≤ b * per n b := by
  have ht : 0 ≤ Sharp.tail n b := by unfold Sharp.tail; positivity
  have hx : 0 ≤ tip n b := by unfold tip; positivity
  have hy : 0 ≤ Sharp.ratio n b := by unfold Sharp.ratio; positivity
  have hi : 0 ≤ inner n b := by unfold inner; positivity
  have ho : 0 ≤ outer n b := by unfold outer; positivity
  have he (j : ℕ) (hj : j ∈ range b) : ∑ t ∈ slice s j, overlap s t ≤ per n b := by
    have hu := mem_range.mp hj
    have hu' : ∑ t ∈ slice s j, overlap s t =
        (slice s j).card * ((2:ℝ)^(j.choose 2) - 1) := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun t ht => by rw [overlap,(mem_filter.mp ht).2]
    rw [hu', per]
    by_cases h2 : j < 2
    · rw [Nat.choose_eq_zero_of_lt h2,pow_zero,sub_self,mul_zero]
      positivity
    apply le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity))
    rcases le_total b (5*j) with hg|hg
    · apply le_trans _ (le_add_of_nonneg_right (by positivity))
      by_cases hg' : b ≤ j+5
      · apply (tip_bound s hu.le hg').trans
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (pow_le_of_le_one hx hd (show b-j ≠ 0 by omega)).trans
          (le_add_of_nonneg_right (by positivity))
      apply (Sharp.near_bound s hu.le hg).trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (pow_le_pow_of_le_one ht hc (show 5 ≤ b-j by omega)).trans
        (le_add_of_nonneg_left hx)
    apply le_trans _ (le_add_of_nonneg_left (by positivity))
    by_cases hj' : j = 2
    · subst j
      exact (base_bound s hu.le (by norm_num) hn).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
    exact (far_three s (by omega) hg hn hr).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))
  have hh := sum_le_sum he
  rw [sum_const,card_range,nsmul_eq_mul] at hh
  apply le_trans _ hh
  simp only [slice,sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro t _
  by_cases he : s = t
  · subst t
    simp [(mem_powersetCard.mp s.property).2]
  have hu : (s.val ∩ t.val).card < b := by
    have ha := (mem_powersetCard.mp s.property).2
    have hb := (mem_powersetCard.mp t.property).2
    by_contra! h
    exact he (Subtype.ext ((eq_of_subset_of_card_le inter_subset_left (ha.le.trans h)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (hb.le.trans h))))
  simp [hu, he]

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

variable {n b : ℕ}

def total (n b : ℕ) := b * expected n b * (inner n b + expected n b * outer n b)

theorem charge (hn : b ≤ n) (hr : Sharp.ratio n b ≤ 1) (hc : Sharp.tail n b ≤ 1)
    (hd : tip n b ≤ 1) {D : ℝ} (hD : 0 ≤ D) :
    (cand n b).price univ (fun _ _ => D) ≤
      Fintype.card (Graph n) * total n b * D / 2 := by
  let C := (Fintype.card (Graph n):ℝ) * ((2:ℝ)^(b.choose 2))⁻¹ * ((2:ℝ)^(b.choose 2))⁻¹ * D
  have he (s t : Label n b) : (if s = t then 0 else (cand n b).cov s t * D) =
      C * (if s = t then 0 else overlap s t) := by
    split
    · simp
    rw [cand,labels_cov,labels_p,labels_p,(mem_powersetCard.mp s.property).2,
      (mem_powersetCard.mp t.property).2]
    unfold C overlap
    ring
  unfold Palm.price
  simp only [he,← mul_sum]
  have hs := sum_le_sum (s := univ) (fun s _ => row s hn hr hc hd)
  rw [sum_const,card_univ,nsmul_eq_mul,size] at hs
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (mul_le_mul_of_nonneg_left hs (by unfold C; positivity : 0 ≤ C)).trans_eq
  unfold C per total expected
  field_simp


end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

variable {u b : ℕ → ℕ} {a : ℝ} (h : Peak u b a)
include h

theorem tip_rate : OrderAt u (fun i => tip (u i) (b i)) (-1) := by
  have he := h.dyadic.div (OrderAt.fixed h.large
    (show 0 < (2:ℝ)^(3:ℝ) by positivity))
  have ht := (h.small.mul (OrderAt.base h.large)).div he
  norm_num at ht
  apply ht.cong
  filter_upwards with i
  rw [tip,Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_natCast]
  norm_num

theorem base_rate : OrderAt u (fun i => base (u i) (b i)) (-1) := by
  have he := ((h.small.nat 2).mul (OrderAt.fixed h.large
    (show 0 < (2:ℝ) by norm_num))).div h.denominator
  norm_num at he
  exact he

theorem total_rate (ha : 1 ≤ a) : OrderAt u (fun i => total (u i) (b i)) (2*a-2) := by
  have hi := (tip_rate h).add (h.sharp_tail.nat 5) h.large
  have ho := ((base_rate h).nat 2).add (h.sharp_ratio.nat 3) h.large
  have ht := (h.small.mul h.amount).mul (hi.add (h.amount.mul ho) h.large)
  rw [show 0 + a + max (max (-1) ((5:ℕ) * (-(1/5:ℝ)))) (a + max ((2:ℕ) * (-1:ℝ)) ((3:ℕ) * (-(4/5:ℝ)))) =
      2*a-2 by push_cast;rw [max_eq_left (by norm_num : (-1:ℝ) ≥ 5 * -(1/5)),max_eq_left
        (by norm_num : (2:ℝ)* -1 ≥ 3 * -(4/5)),max_eq_right (by linarith)];ring] at ht
  exact ht

theorem eventual_charge : ∀ᶠ i in atTop, ∀ D : ℝ, 0 ≤ D →
    (cand (u i) (b i)).price univ (fun _ _ => D) ≤
      Fintype.card (Graph (u i)) * total (u i) (b i) * D / 2 := by
  have ho := OrderAt.fixed h.large zero_lt_one
  filter_upwards [h.lt,h.sharp_ratio.smaller ho h.large (by norm_num),
    h.sharp_tail.smaller ho h.large (by norm_num),
    (tip_rate h).smaller ho h.large (by norm_num)] with i hi hr hs ht
  exact fun _ => charge hi.le hr.le hs.le ht.le

end Response.Zigzag.Replica
end
