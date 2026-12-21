module

public import Response.Zigzag.Mix
public import Response.Zigzag.Paid
@[expose] public section
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Tilt
variable {n b m s l : ℕ} {K r d' : ℝ} {G : Graph n}

theorem trade (h : narrow n b K) (hm : m ≤ s)
    (hs : 60*s*b ≤ n) (hl : l + count b G ≤ (n-3*s*b).choose b)
    (hr : r ≤ price n b) (hr' : r ≤ 1) (hr0 : 0 ≤ r)
    (hd : d' ≤ ((2:ℝ)^(b.choose 2)-1)*s)
    (hd' : d' ≤ l*r/2)
    {T : Finset (Label n b)} (hT : T ∈ (seen G b).powerset) :
    d' * mix b K m G T ≤ (∑ i, offer (mix b K m G) (seen G b) T i)/2 +
      ((2:ℝ)^(b.choose 2)-1)*(T.card*mix b K m G T) := by
  have hb := h.1.size
  have hc := sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := b.choose 2))
  apply paid.mix (v := fixed K m) (S := (seen G (b+1)).powerset)
  intro U _
  apply paid.of_choice (fixed_nn U) hc hr'
  intro hw
  obtain ⟨ha,_,hu,hu',_⟩ := fixed_ok hw
  by_cases ht : s ≤ T.card
  · exact Or.inl (hd.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast ht) hc))
  right
  have he : U.card*(b+1) ≤ 2*s*b := by
    have hv : U.card ≤ s := hu'.trans hm
    nlinarith [Nat.mul_le_mul_right b hv,show s ≤ s*b from Nat.le_mul_of_pos_right s (by omega)]
  have hx : (used T ∪ used U).card ≤ 3*s*b := by
    apply (card_union_le _ _).trans
    rw [covered ha,covered hu]
    nlinarith [Nat.mul_le_mul_right b ((lt_of_not_ge ht).le)]
  let W := fresh (used T ∪ used U) b
  have hv : l + count b G ≤ W.card := by
    unfold W
    rw [num_fresh]
    exact hl.trans (Nat.choose_mono _ (Nat.sub_le_sub_left hx _))
  have hL : l ≤ (W \ seen G b).card :=
    (Nat.le_sub_of_add_le hv).trans (le_card_sdiff _ _)
  refine ⟨_,hd'.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hL) hr0) (by norm_num)),?_⟩
  intro i hi
  obtain ⟨hi',hi''⟩ := mem_sdiff.mp hi
  have ht' : 20*U.card*(b+1) ≤ n := by nlinarith
  have hf : fits (remnant n b U.card) b (T.card+1) := by
    unfold fits remnant
    have hh : T.card+1 ≤ s := by omega
    apply Nat.le_sub_of_add_le
    nlinarith [Nat.mul_le_mul_right b hh]
  refine ⟨hi'',(mul_le_mul_of_nonneg_right hr (fixed_nn U T)).trans ?_⟩
  convert fixed_insert h hw ht' hf (fun ha' => hi'' (mem_powerset.mp hT ha')) (mem_filter.mp hi').2 using 1
  congr 3
  apply Subsingleton.elim
end Response.Zigzag.Tilt
