module

public import Response.Zigzag.Stars
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Cover
open Residue
variable {n b : ℕ} {l h : ℝ}

def subtotal (n b k : ℕ) (l : ℝ) :=
  (b+1:ℝ)*(2*premium b * bill n b k 1 l)

def bound (n b : ℕ) (l : ℝ) :=
  2*subtotal n b 2 l ^ 2 + subtotal n b 3 l

def failure (n b : ℕ) (l h t : ℝ) :=
  univ.filter (fun G : Graph n => t < tail (seen G b) l h (b-1))

theorem tail_total (g : Good n b) (he : expected n (b+1) ≤ expected n b)
    (hb : 1 ≤ b) (hl : 0 ≤ l) (hh : l ≤ h) (hh' : h ≤ 3) (hs : subtotal n b 2 l ≤ 1/2) :
    ∑ G ∈ (bad n b)ᶜ, tail (seen G b) l h (b-1) ≤ Fintype.card (Graph n) * bound n b l := by
  have ha (G : Graph n) (hg : G ∈ (bad n b)ᶜ) : limited (bases b G) := by
    by_contra hn
    exact mem_compl.mp hg (mem_filter.mpr ⟨mem_univ _,hn⟩)
  refine total (menu n b) (fun _ _ _ ht => (mem_base ht).1) (p_nn b)
    (base_moment _ b ha) (fun G _ => base_covers b G) hl hh
    (by have := g.size; omega) (by have := g.size; omega) ?_
  intro J hJ w
  have hw (T) : 0 ≤ w T := mul_nonneg (by unfold activity; positivity)
    (sum_nonneg fun _ _ => p_nn _ _)
  have ht (k : ℕ) := sum_bound g hl (hh.trans hh') hh' (prem_nn b) he
    (by omega : J.card ≤ b+1) (by omega : J.card+1 ≤ b) k
  have h₂ : ∑ T ∈ masks J, w T ≤ subtotal n b 2 l := ht 2
  refine ⟨h₂.trans hs,add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sum_nonneg fun _ _ => hw _) h₂ 2) (by norm_num)) ?_⟩
  refine le_trans ?_ (ht 3)
  apply sum_le_sum_of_subset_of_nonneg
  · intro T ht
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ht).1).1,(mem_filter.mp ht).2⟩
  exact fun T _ _ => hw T
end Cover

namespace Cover
open Residue
variable {u b : ℕ → ℕ} {a l h v : ℝ} (H : Peak u b a)

include H

theorem subtotal_rate {k : ℕ} (hk : k ≤ 3) (hl : 0 ≤ l) :
    OrderAt u (fun i => subtotal (u i) (b i) k l) (max (a-k) (l*(2/log 2)-1)) := by
  have hh := OrderAt.fixed H.large (by norm_num : (0:ℝ) < 2)
  have he := ((H.small.add (OrderAt.fixed H.large zero_lt_one) H.large)).mul
    ((hh.mul (prem_rate H)).mul (bill_rate H hk (by decide : 1 ≤ 2) hl))
  simpa [subtotal] using he

set_option maxRecDepth 4096 in
theorem tail_rare (ha : 1 ≤ a) (ha' : a ≤ 4/3) (hl : 0 ≤ l) (hh : l ≤ h) (hh' : h ≤ 3)
    (hv : v < 0) (hv' : 2*(a-2) < v) (hv'' : a-3 < v) (hu : l*(2/log 2)-1 < v) :
    rare (u := u) fun i => failure (u i) (b i) l h ((u i:ℝ)^v) := by
  have h₂ := subtotal_rate H (by decide : 2 ≤ 3) hl
  have h₃ := subtotal_rate H (le_refl 3) hl
  have hs := ((OrderAt.fixed H.large (by norm_num : (0:ℝ) < 2)).mul (h₂.nat 2)).add h₃ H.large
  have hw := (OrderAt.base H.large).power v
  push_cast at h₂ hs
  have hx := (hs.div hw).zero H.large (by
    rw [sub_neg,mul_one,zero_add,max_lt_iff,max_lt_iff]
    refine ⟨?_,hv'',hu⟩
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),max_lt_iff]
    exact ⟨hv',by linarith⟩)
  have hy := h₂.smaller (OrderAt.fixed H.large (by norm_num : (0:ℝ) < 1/2)) H.large
    (max_lt (by linarith) (by linarith))
  let E (i : ℕ) := failure (u i) (b i) l h ((u i:ℝ)^v) ∩ (bad (u i) (b i))ᶜ
  have hr : rare E := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx
    · exact Eventually.of_forall fun _ => fraction_nonneg _
    filter_upwards [starts H,falling H,H.big.eventually (eventually_ge_atTop 1),hy,hw.pos]
      with i g he hb hs' hp
    have hh₁ := tail_total g he (by exact_mod_cast hb) hl hh hh' hs'.le
    have hh₂ : ((E i).card:ℝ) * (u i:ℝ)^v ≤
        Fintype.card (Graph (u i)) * bound (u i) (b i) l := by
      rw [← nsmul_eq_mul,← sum_const]
      refine le_trans (sum_le_sum (s := E i) (fun G hg =>
        (mem_filter.mp (mem_inter.mp hg).1).2.le)) (le_trans ?_ hh₁)
      refine sum_le_sum_of_subset_of_nonneg inter_subset_right ?_
      intro G _ _
      unfold tail
      exact sum_nonneg fun _ _ => mul_nonneg (by positivity)
        (by unfold costOf; split; positivity;exact le_rfl)
    rw [fraction,div_le_div_iff₀ (by positivity) hp]
    exact hh₂.trans_eq (mul_comm _ _)
  refine rare.sub (hr.add (no_bad H (by linarith) (by linarith))) ?_
  refine Eventually.of_forall fun i G hg => ?_
  by_cases hb : G ∈ bad (u i) (b i)
  · exact mem_union_right _ hb
  exact mem_union_left _ (mem_inter.mpr ⟨hg,mem_compl.mpr hb⟩)

end Cover
#print axioms Cover.tail_rare

namespace Cover
open Residue
variable {u b : ℕ → ℕ} {a : ℝ} (H : Peak u b a)

def tails (n b : ℕ) :=
  failure n b 0.055 0.055 ((n:ℝ)^(-(0.82:ℝ))) ∪ failure n b 0.21 2.06 ((n:ℝ)^(-(0.35:ℝ)))

include H
theorem no_tails (ha : 1 ≤ a) (ha' : a ≤ 4/3) :
    rare (u := u) fun i => tails (u i) (b i) := by
  have hh : 2/log 2 < 3 := (div_lt_iff₀ base_pos).mpr (by linarith [Real.log_two_gt_d9])
  exact rare.add
    (tail_rare H ha ha' (by norm_num) le_rfl (by norm_num)
      (by norm_num) (by linarith) (by linarith) (by linarith))
    (tail_rare H ha ha' (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by linarith) (by linarith) (by linarith))

end Cover
#print axioms Cover.no_tails

end Response.Zigzag.Replica
end
