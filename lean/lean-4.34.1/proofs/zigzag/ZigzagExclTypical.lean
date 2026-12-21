module

public import ZigzagExclSum
@[expose] public section

/-! Exceptional menus in the high phase.
For peak exponent below one the dirt scale freezes at exponent −1.
The tail estimate is used at an arbitrarily small positive rate. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica

namespace Cover
open Residue
variable {u b : ℕ → ℕ} {a l h v : ℝ} (H : Peak u b a)
include H

set_option maxRecDepth 4096 in
theorem sparse_tail_rare (ha : 0 ≤ a) (ha' : a < 1) (hl : 0 ≤ l) (hh : l ≤ h) (hh' : h ≤ 3)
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

namespace Hazard
open Residue
variable {u b : ℕ → ℕ} {a v : ℝ} (h : Peak u b a)
include h

theorem sparse_scale_rate (ha : a < 1) : OrderAt u (fun i => scale (u i) (b i)) (-1) := by
  have hh := Cover.subtotal_rate h (by decide : 2 ≤ 3) (le_refl 0)
  have hc := (Cover.prem_rate h).mul (Root.next h)
  have he := (hc.mul (h.small.add (OrderAt.fixed h.large zero_lt_one) h.large)).div h.amount
  push_cast at hh
  rw [zero_mul,zero_sub,max_eq_right (by linarith : a-2 ≤ -1)] at hh
  rw [max_self,show (0:ℝ)+(a-1)+0-a = -1 from by ring] at he
  simpa only [scale,full,max_self] using hh.add he h.large

set_option maxRecDepth 4096 in
theorem sparse_dirt_rare (ha : 0 ≤ a) (ha' : a < 1) (hv : a-1 < v) :
    rare (u := u) fun i => univ.filter (fun G : Graph (u i) =>
      (u i:ℝ)^v < dirt (seen G (b i))) := by
  have hs := sparse_scale_rate h ha'
  have ht := hs.smaller (OrderAt.fixed h.large (by norm_num : (0:ℝ) < 1/2)) h.large (by linarith)
  have hw := (OrderAt.base h.large).power v
  have hc := OrderAt.fixed h.large (by norm_num : (0:ℝ) < 4)
  have he := (((hc.mul h.amount).mul hs).div hw).zero h.large (by linarith)
  let E (i : ℕ) := ((Cover.bad (u i) (b i))ᶜ).filter fun G => (u i:ℝ)^v < dirt (seen G (b i))
  have hr : rare E := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    · exact Eventually.of_forall fun _ => fraction_nonneg _
    filter_upwards [Cover.starts h,Cover.falling h,ht,hw.pos] with i hi hi' ht' hw'
    rw [fraction,div_le_div_iff₀ (by positivity) hw']
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans (sum_le_sum (s := E i) (fun G hg => (mem_filter.mp hg).2.le))
      (le_trans ?_ ((dirt_total hi hi' ht'.le).trans_eq (mul_comm _ _)))
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun G _ _ =>
      sum_nonneg fun _ _ => dirty_nn _ _
  refine rare.sub (hr.add (Cover.no_bad h (by linarith) (by linarith))) ?_
  refine Eventually.of_forall fun i G hG => ?_
  by_cases hb : G ∈ Cover.bad (u i) (b i)
  · exact mem_union_right _ hb
  exact mem_union_left _ (mem_filter.mpr ⟨mem_compl.mpr hb,(mem_filter.mp hG).2⟩)
end Hazard

namespace Laplace
open Residue
variable {u a : ℕ → ℕ} {δ r d m : ℝ}

theorem typical (h : Peak u a δ) (hd : 0 ≤ δ) (hd' : δ < 1)
    (hd₁ : δ < d) (hd₂ : d < 1) (hm' : m < 1)
    (hr : 0 < r) (hr' : r ≤ 0.001) (hu : 12*r < m) :
    rare (u := u) fun i => univ.filter (fun G =>
      ¬Typical (seen G (a i)) ((u i:ℝ)^d) 1 r ((u i:ℝ)^(m-1))) := by
  have hn := OrderAt.base h.large
  have hw := hn.power d
  rw [mul_one] at hw
  have hc := count_tail h hw hd₁
  have hx := Hazard.sparse_dirt_rare h hd hd' (by linarith : δ-1 < 0)
  have hb : 2/log 2 < 3 := (div_lt_iff₀ base_pos).mpr (by linarith [Real.log_two_gt_d9])
  have ht := Cover.sparse_tail_rare h hd hd' (by linarith : 0 ≤ 2*r) le_rfl
    (by linarith) (by linarith : m/2-1 < 0) (by linarith) (by linarith)
    (by nlinarith)
  have hs := ((rough_rate h hw).add (hn.power (m/2-1)) h.large).smaller (hn.power (m-1))
    h.large (by rw [max_lt_iff];constructor <;> linarith)
  refine rare.sub ((hc.add hx).add ht) ?_
  filter_upwards [hs] with i hi
  intro G hG
  by_contra hg
  simp only [mem_union,not_or] at hg
  apply (mem_filter.mp hG).2
  refine ⟨le_of_not_gt (fun hh => hg.1.1 (mem_filter.mpr ⟨mem_univ _,hh⟩)),?_,?_⟩
  · by_contra! hh
    exact hg.1.2 (mem_filter.mpr ⟨mem_univ _,by simpa using hh⟩)
  refine le_trans (add_le_add le_rfl ?_) hi.le
  exact le_of_not_gt (fun hh => hg.2 (mem_filter.mpr ⟨mem_univ _,hh⟩))
#print axioms typical
end Laplace
end Response.Zigzag.Replica
end
