module

public import ZigzagMenuLossWindow
public import ZigzagMenuOne
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.MenuAnchor
open Tilt Residue
variable {n a : ℕ} {K : ℝ} {G : Graph n}

theorem trim_price (hk : Bracket n a K) {U T : Finset (Label n a)} (hs : T ⊆ U) :
    value (weight K) U - value (weight K) T ≤ log (1+ceiling n a)*((U.card:ℝ)-T.card) := by
  let _ : DecidableEq (Label n a) := fun _ _ => Classical.propDecidable _
  exact Menu.path (value (weight K)) (log (1+ceiling n a)) (Menu.insert_log hk) hs

theorem single_gap (hk : Bracket n a K) (hp : 0 < Tilt.price n a)
    (hf : fits n a (count a G)) :
    F a K G ≤ log (termWeight n a K (clean G a).card) +
      (count a G / Tilt.price n a + log (1+ceiling n a)*loss a G) := by
  have hs : clean G a ⊆ seen G a := filter_subset _ _
  have ht : (clean G a).card ≤ count a G := card_le_card hs
  have hc : fits n a (clean G a).card :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht)).trans hf
  have hl := one_clean hk hp (clean G a) hc
  have hw := trim_price hk hs
  have he : loss a G = (count a G:ℝ) - (clean G a).card := by
    rw [loss,card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]
    rfl
  rw [he]
  change value (weight K) (seen G a) ≤ _
  change (clean G a).card ≤ (seen G a).card at ht
  change _ ≤ _ + (((seen G a).card:ℝ) / Tilt.price n a +
    log (1+ceiling n a)*(((seen G a).card:ℝ)-(clean G a).card))
  linarith only [hw,hl,div_le_div_of_nonneg_right (Nat.cast_le.mpr ht) hp.le]

#print axioms single_gap
variable {u A : ℕ → ℕ} {δ : ℝ}

def waste {n : ℕ} (a : ℕ) (G : Graph n) :=
  count a G / Tilt.price n a + log (1+ceiling n a)*loss a G

theorem waste_rare (h : Peak u A δ) (hd : δ ≤ 1/2) :
    rare (u:=u) fun i => univ.filter (fun G => (u i:ℝ)^(0.1:ℝ) < waste (A i) G) := by
  have hn := OrderAt.base h.large
  have hc := hn.power 0.52
  have hv := hn.power 0.03
  have hh := Tilt.price_rate h
  have hr := ((hc.div hh).add (hv.mul hv) h.large).smaller (hn.power 0.1) h.large
    (by rw [max_lt_iff];constructor <;> linarith)
  refine rare.sub ((count_tail h hc (by linarith)).add
    (collision_rare h hd (by norm_num : (0:ℝ)<0.03))) ?_
  filter_upwards [hr,Sampling.ceiling_log h (by norm_num : (0:ℝ)<0.03),hv.pos,hh.pos,
    hn.pos] with i hi he hv' hp hx G hG
  by_contra hy
  simp only [mem_union,mem_filter,mem_univ,true_and,not_or,not_lt] at hy
  rw [mul_comm,← Real.rpow_def_of_pos hx] at he
  exact (mem_filter.mp hG).2.not_ge ((add_le_add
    (div_le_div_of_nonneg_right hy.1 hp.le)
    (mul_le_mul he hy.2 (Nat.cast_nonneg _) hv'.le)).trans hi.le)

#print axioms waste_rare
end Response.Zigzag.Replica.MenuAnchor
