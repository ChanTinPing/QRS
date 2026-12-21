module

public import Response.Zigzag.Hazard
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Hazard
open Residue
variable {n b : ℕ} {Y : Finset (Label n b)} {F E : ER.Edges n} {J : Finset (Label n b)}
  {s t : Label n b}

def plain (s t : Label n b) := (2:ℝ)^((s.val ∩ t.val).card.choose 2) / 2^(b.choose 2)

theorem flip (s t : Label n b) : plain s t = plain t s := by unfold plain;rw [inter_comm]

theorem near_flip : t ∈ near s ↔ s ∈ near t := by simp [near,inter_comm,ne_comm]

theorem plain_sum (g : Cover.Good n b) (he : expected n (b+1) ≤ expected n b)
    (s : Label n b) : ∑ t ∈ near s, plain s t ≤ Cover.subtotal n b 2 0 := by
  let R := s.val.powerset.filter fun T => 2 ≤ T.card ∧ T.card+1 ≤ b
  let f (T : Block n) := Cover.intensityCost n b 0 0 (Cover.premium b) T
  have hh (t) (ht : t ∈ near s) : (s.val ∩ t.val) ∈ R := by
    obtain ⟨_,hne,hc⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨mem_powerset.mpr inter_subset_left,hc,?_⟩
    have hs := (mem_powersetCard.mp s.property).2
    have ht := (mem_powersetCard.mp t.property).2
    by_contra! h
    exact hne (Subtype.ext ((eq_of_subset_of_card_le
      (show s.val ∩ t.val ⊆ t.val from inter_subset_right) (by omega)).symm.trans
      (eq_of_subset_of_card_le inter_subset_left (by omega))))
  have hx := Cover.truncated g (le_refl 0) (by norm_num) (by norm_num : (0:ℝ) ≤ 3)
    (Cover.prem_nn b) he (Nat.le_succ_of_le (mem_powersetCard.mp s.property).2.le) 1 2
  refine le_trans ?_ hx
  rw [← sum_fiberwise_of_maps_to hh]
  apply sum_le_sum
  intro T _
  let U := (near s).filter fun t => s.val ∩ t.val = T
  have hu : U.image Subtype.val ⊆ Cover.labels (Cover.menu n b) T := by
    intro V hv
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr ⟨mem_union_left _ t.property,(mem_filter.mp ht).2 ▸ inter_subset_right⟩
  rw [Cover.intensityCost,Cover.intensity,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ =>
    mul_nonneg (by unfold Cover.activity; positivity) (Cover.p_nn _ _)))
  rw [sum_image Subtype.val_injective.injOn]
  apply sum_le_sum
  intro t ht
  have hp : 1 ≤ Cover.premium b := by
    unfold Cover.premium Cover.allowance
    nlinarith [Nat.cast_nonneg (α := ℝ) b]
  simp only [plain,(mem_filter.mp ht).2,Cover.activity,Cover.fee,ite_self,zero_mul,exp_zero,one_mul,
    Cover.pay,(mem_powersetCard.mp t.property).2]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hp) (by positivity)
end Hazard

namespace Hazard
open Residue
variable {n b : ℕ} {Y : Finset (Label n b)} {F E : ER.Edges n} {J : Finset (Label n b)}
  {s t : Label n b}

def dirty (Y : Finset (Label n b)) (t : Label n b) :=
  if t ∈ Y ∨ Disjoint (inside t.val) (Zigzag.holes Y) then 0 else prob Y t

theorem dirty_nn (Y : Finset (Label n b)) (t : Label n b) : 0 ≤ dirty Y t := by
  unfold dirty prob
  split <;> positivity

theorem prob_bound (hs : s ∈ generic Y F) (ht : t ∈ near s) :
    prob Y t ≤ 1/(2:ℝ)^(b.choose 2) + dirty Y t := by
  have hn : t ∉ Y := by
    intro hy
    have hh := Nat.choose_pos (mem_filter.mp ht).2.2
    rw [← inside_size,inside_inter] at hh
    obtain ⟨e,he⟩ := card_pos.mp hh
    exact disjoint_left.mp (mem_filter.mp hs).2.1 (mem_inter.mp he).1
      (mem_biUnion.mpr ⟨t,hy,(mem_inter.mp he).2⟩)
  unfold dirty
  split
  · rename_i h
    rw [prob,free,sdiff_eq_self_of_disjoint (h.resolve_left hn),inside_size,
      (mem_powersetCard.mp t.property).2,add_zero]
  exact le_add_of_nonneg_left (by positivity)
end Hazard

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Hazard
open Residue
variable {n b : ℕ} {Y : Finset (Label n b)} {F E : ER.Edges n} {J : Finset (Label n b)}
  {s t : Label n b}

def dirt (Y : Finset (Label n b)) := ∑ t, dirty Y t

theorem reverse_sum (g : Cover.Good n b) (he : expected n (b+1) ≤ expected n b)
    (Y J : Finset (Label n b)) :
    ∑ s ∈ J, ∑ t ∈ near s, dirty Y t * plain s t ≤ dirt Y * Cover.subtotal n b 2 0 := by
  let f (s t : Label n b) := if t ∈ near s then dirty Y t * plain s t else 0
  have hh (s) : ∑ t ∈ near s, dirty Y t * plain s t = ∑ t, f s t := by
    unfold f
    rw [← sum_filter]
    congr 1
    ext t
    simp only [mem_filter,mem_univ,true_and]
  simp_rw [hh]
  rw [sum_comm,dirt,sum_mul]
  apply sum_le_sum
  intro t _
  have hx : ∑ s ∈ J, f s t = dirty Y t * ∑ s ∈ J.filter (fun s => s ∈ near t), plain t s := by
    rw [mul_sum,sum_filter]
    apply sum_congr rfl
    intro s _
    unfold f
    simp only [near_flip (t := t) (s := s),flip s t]
  rw [hx]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (plain_sum g he t)) (dirty_nn _ _)
  exact sum_le_sum_of_subset_of_nonneg (fun _ hs => (mem_filter.mp hs).2)
    (fun _ _ _ => by unfold plain; positivity)

def budget (Y : Finset (Label n b)) (F : ER.Edges n) :=
  ((generic Y F).card:ℝ)/(2:ℝ)^(b.choose 2)

theorem debit_bound (g : Cover.Good n b) (he : expected n (b+1) ≤ expected n b)
    (Y : Finset (Label n b)) (F : ER.Edges n) :
    ∑ s ∈ generic Y F, debit Y s ≤
      -budget Y F + 4*(budget Y F + dirt Y) * Cover.subtotal n b 2 0 := by
  let J := generic Y F
  let R := Cover.subtotal n b 2 0
  let z := 1/(2:ℝ)^(b.choose 2)
  have hz : 0 ≤ z := by unfold z; positivity
  have hh (s) (hs : s ∈ J) : debit Y s ≤
      -z + 4*(z*R + ∑ t ∈ near s, dirty Y t * plain s t) := by
    have hu : ∑ t ∈ near s, correction Y s t / (2:ℝ)^(b.choose 2) ≤
        ∑ t ∈ near s, 2*(z+dirty Y t)*plain s t := by
      apply sum_le_sum
      intro t ht
      rw [correction,mul_div_assoc,← show plain s t = _ from rfl]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (prob_bound hs ht) (by norm_num)) (by positivity)
    simp only [mul_assoc,add_mul,mul_add,sum_add_distrib,← mul_sum,← sum_div] at hu
    have hp := mul_le_mul_of_nonneg_left (plain_sum g he s) hz
    unfold debit R z at *
    simp only [div_eq_mul_inv] at *
    linarith
  refine le_trans (sum_le_sum hh) ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
  have ha := reverse_sum g he Y J
  unfold budget R J z at *
  simp only [div_eq_mul_inv] at *
  linarith
end Hazard
#print axioms Hazard.debit_bound

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Hazard
open Residue
variable {n b : ℕ} {Y : Finset (Label n b)} {F E : ER.Edges n} {J : Finset (Label n b)}
  {s t : Label n b}

def step (t : Label n b) (U : Block n) :=
  if U = t.val then (0:ℝ) else 2^((t.val ∩ U).card.choose 2) - 1

theorem step_nn (t : Label n b) (U : Block n) : 0 ≤ step t U := by
  unfold step
  split
  · exact le_rfl
  exact sub_nonneg.mpr (one_le_pow₀ (by norm_num))

def spread (t : Label n b) (G : Graph n) :=
  ∏ U ∈ Cover.bases b G, (1+step t U)

theorem spread_bound (t : Label n b) (G : Graph n) :
    1 + dirty (seen G b) t * 2^(b.choose 2) / 2 ≤ spread t G := by
  unfold dirty
  split
  · rw [zero_mul,zero_div,add_zero]
    exact one_le_prod₀ (fun U _ => le_add_of_nonneg_right (step_nn t U))
  rename_i h
  obtain ⟨hn,hd⟩ := not_or.mp h
  let B := Cover.bases b G
  let M := inside t.val ∩ Zigzag.holes (seen G b)
  have hc : M.card ≤ ∑ U ∈ B,(t.val ∩ U).card.choose 2 := by
    have hm : M ⊆ B.biUnion (fun U => inside (t.val ∩ U)) := by
      intro e he
      obtain ⟨h,h'⟩ := mem_inter.mp he
      obtain ⟨U,hu,hU⟩ := mem_biUnion.mp ((Cover.base_covers b G).1 h')
      exact mem_biUnion.mpr ⟨U,hu,by rw [inside_inter];exact mem_inter.mpr ⟨h,hU⟩⟩
    exact le_trans (card_le_card hm) (le_trans card_biUnion_le
      (sum_le_sum fun U _ => (inside_size _).le))
  have he (U) (hu : U ∈ B) :
      1 + step t U = (2:ℝ)^((t.val ∩ U).card.choose 2) := by
    have hh : U ≠ t.val := by
      rintro rfl
      obtain ⟨s,hs,h'⟩ := (Cover.mem_base hu).2.2.1
      have hh := eq_of_subset_of_card_le h' ((mem_powersetCard.mp t.property).2.trans_le
        (mem_powersetCard.mp s.property).2.ge)
      exact hn (Subtype.ext hh ▸ hs)
    rw [step,ite_eq_right hh]
    ring
  have hh : spread t G = (2:ℝ)^(∑ U ∈ B,(t.val ∩ U).card.choose 2) := by
    unfold spread
    rw [prod_congr rfl he,prod_pow_eq_pow_sum]
  have hm : 2 ≤ (2:ℝ)^M.card := by
    have he : 1 ≤ M.card := card_pos.mpr (by
      obtain ⟨e,he,he'⟩ := not_disjoint_iff.mp hd
      exact ⟨e,mem_inter.mpr ⟨he,he'⟩⟩)
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he
  have hx : (free (seen G b) t).card + M.card = b.choose 2 := by
    unfold free M
    rw [card_sdiff_add_card_inter,inside_size,(mem_powersetCard.mp t.property).2]
  rw [hh]
  refine le_trans ?_ (pow_le_pow_right₀ (by norm_num) hc)
  rw [prob,← hx,pow_add,← mul_assoc,one_div,inv_mul_cancel₀ (by positivity),one_mul]
  linarith
end Hazard

namespace Hazard
open Residue
variable {n b : ℕ}

theorem cancelled {A : Type} [DecidableEq A] (B : Finset A) (f : A → ℝ) :
    (∏ i ∈ B, (1+f i))-1 = ∑ R ∈ B.powerset.erase ∅, ∏ i ∈ R, f i := by
  classical
  have hh := Finset.prod_add f (fun _ => (1:ℝ)) B
  simp only [prod_const_one,mul_one,add_comm _ (1:ℝ)] at hh
  rw [hh,← sum_erase_add _ _ (show (∅ : Finset A) ∈ B.powerset by simp),prod_empty,add_sub_cancel_right]

theorem spread_sum (A : Finset (Graph n)) (t : Label n b)
    (h : ∀ G ∈ A, Cover.limited (Cover.bases b G)) :
    ∑ G ∈ A, (spread t G - 1) ≤
      Fintype.card (Graph n) * (exp (∑ U ∈ Cover.menu n b, step t U * Cover.p b U)-1) := by
  let D := Cover.menu n b
  let w (R : Finset (Block n)) := ∏ U ∈ R, step t U
  have hn (R) : 0 ≤ w R := prod_nonneg fun _ _ => step_nn _ _
  have hx (G : Graph n) : spread t G - 1 ≤ ∑ R ∈ D.powerset.erase ∅,
      if R ⊆ Cover.bases b G then w R else 0 := by
    rw [spread,cancelled,← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hn _)
    intro R hr
    obtain ⟨he,hb⟩ := mem_erase.mp hr
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨he,mem_powerset.mpr (fun _ hu =>
      (Cover.mem_base (mem_powerset.mp hb hu)).1)⟩,mem_powerset.mp hb⟩
  have he : ∏ U ∈ D, (1+step t U * Cover.p b U) ≤ exp (∑ U ∈ D, step t U * Cover.p b U) := by
    rw [Real.exp_sum]
    exact prod_le_prod₀ (fun _ _ => add_nonneg zero_le_one (mul_nonneg (step_nn _ _) (Cover.p_nn _ _)))
      (fun U _ => by linarith [add_one_le_exp (step t U * Cover.p b U)])
  refine le_trans (sum_le_sum (fun G _ => hx G)) (le_trans ?_
    (mul_le_mul_of_nonneg_left (sub_le_sub he (le_refl 1)) (by positivity)))
  rw [sum_comm,cancelled,mul_sum]
  apply sum_le_sum
  intro R _
  rw [← sum_filter,sum_const,nsmul_eq_mul,prod_mul_distrib,mul_comm (∏ U ∈ R, step t U),← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hn R)
  have hh := Cover.base_moment A b h R Subtype.val Subtype.val_injective
  rw [← prod_attach] 
  refine le_trans ?_ hh
  unfold tally
  rw [Nat.cast_le]
  apply card_le_card
  intro G hg
  exact (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ G).mpr
    ⟨(mem_filter.mp hg).1,fun i => (mem_filter.mp hg).2 i.property⟩
end Hazard

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Hazard
open Residue
variable {n b : ℕ}

def full (n b : ℕ) :=
  Cover.premium b * expected n (b+1) * (b+1:ℝ) / expected n b

def scale (n b : ℕ) := Cover.subtotal n b 2 0 + full n b

theorem upper_full (g : Cover.Good n b) (t : Label n b) :
    (2:ℝ)^(b.choose 2) * Cover.intensity (powersetCard (b+1) (univ : Block n))
      (Cover.pay (Cover.premium b)) t.val = full n b := by
  have hc := (mem_powersetCard.mp t.property).2
  have he := Cover.slice t.val (Nat.le_succ_of_le hc.le) (Cover.premium b)
  rw [hc,Nat.choose_succ_self_right,Nat.cast_add,Nat.cast_one] at he
  have hp := Nat.choose_pos g.size.le
  unfold full expected
  unfold expected at he
  rw [← he]
  field_simp

theorem step_bound (g : Cover.Good n b) (he : expected n (b+1) ≤ expected n b)
    (t : Label n b) :
    ∑ U ∈ Cover.menu n b, step t U * Cover.p b U ≤ scale n b := by
  let R := t.val.powerset.filter fun T => 2 ≤ T.card ∧ T.card+1 ≤ b
  let D := Cover.menu n b
  let M := (powersetCard (b+1) (univ : Block n))
  let C := Cover.labels M t.val
  let f (U : Block n) := step t U * Cover.p b U
  have hc := (mem_powersetCard.mp t.property).2
  have hh (U) (hD : U ∈ D) : f U ≤
      (∑ T ∈ R, if T ⊆ U then Cover.activity b 0 0 T * Cover.p b U else 0) +
      (if U ∈ C then (2:ℝ)^(b.choose 2) * Cover.p b U else 0) := by
    have hu (T : Block n) : 0 ≤ if T ⊆ U then Cover.activity b 0 0 T * Cover.p b U else 0 := by
      split
      · exact mul_nonneg (by unfold Cover.activity; positivity) (Cover.p_nn _ _)
      exact le_rfl
    have hp : 0 ≤ if U ∈ C then (2:ℝ)^(b.choose 2) * Cover.p b U else 0 := by
      split
      · exact mul_nonneg (by positivity) (Cover.p_nn _ _)
      exact le_rfl
    have hz : (0:ℝ) ≤ (∑ T ∈ R, if T ⊆ U then Cover.activity b 0 0 T * Cover.p b U else 0) :=
      sum_nonneg fun _ _ => hu _
    by_cases h : U = t.val
    · simp only [f,step,ite_eq_left h,zero_mul]
      exact add_nonneg hz hp
    unfold f step
    rw [ite_eq_right h]
    by_cases hi : (t.val ∩ U).card < 2
    · rw [Nat.choose_eq_zero_of_lt hi,pow_zero,sub_self,zero_mul]
      exact add_nonneg hz hp
    refine le_trans (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (Cover.p_nn _ _)) ?_
    by_cases ht : (t.val ∩ U).card+1 ≤ b
    · have hR : t.val ∩ U ∈ R := mem_filter.mpr ⟨mem_powerset.mpr inter_subset_left,by omega,ht⟩
      refine le_trans ?_ (le_add_of_nonneg_right hp)
      refine le_trans ?_ (single_le_sum (fun T _ => hu T) hR)
      simp [inter_subset_right,Cover.activity,Cover.fee]
    have h' := eq_of_subset_of_card_le (show t.val ∩ U ⊆ t.val from inter_subset_left) (by omega)
    have hs : t.val ⊆ U := h' ▸ inter_subset_right
    have hM : U.card = b+1 := by
      rcases Cover.size_options (by assumption : U ∈ Cover.menu n b) with hU|hU
      · exact (h (eq_of_subset_of_card_le hs (by omega)).symm).elim
      exact hU
    refine le_trans ?_ (le_add_of_nonneg_left hz)
    rw [ite_eq_left (show U ∈ C from mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hM⟩,hs⟩),
      h',hc]
  refine le_trans (sum_le_sum hh) ?_
  rw [sum_add_distrib,sum_comm,scale,← upper_full g t]
  apply add_le_add
  · refine le_trans ?_ (Cover.truncated g (le_refl 0) (by norm_num) (by norm_num : (0:ℝ) ≤ 3)
      (Cover.prem_nn b) he (Nat.le_succ_of_le hc.le) 1 2)
    apply sum_le_sum
    intro T _
    rw [← sum_filter,Cover.intensityCost,Cover.intensity,mul_sum]
    exact le_rfl
  rw [← sum_filter,Cover.intensity,mul_sum]
  exact sum_le_sum_of_subset_of_nonneg (fun _ hu => (mem_filter.mp hu).2)
    (fun _ _ _ => mul_nonneg (by positivity) (Cover.p_nn _ _))
end Hazard

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Hazard
open Residue
variable {n b : ℕ}

set_option maxRecDepth 4096 in
theorem dirt_total (g : Cover.Good n b) (he : expected n (b+1) ≤ expected n b)
    (hs : scale n b ≤ 1/2) :
    ∑ G ∈ (Cover.bad n b)ᶜ, dirt (seen G b) ≤
      Fintype.card (Graph n) * (4*expected n b*scale n b) := by
  let A := (Cover.bad n b)ᶜ
  let N := (Fintype.card (Graph n):ℝ)
  let W := scale n b
  have hh (G : Graph n) (hg : G ∈ A) : Cover.limited (Cover.bases b G) := by
    by_contra hn
    exact mem_compl.mp hg (mem_filter.mpr ⟨mem_univ _,hn⟩)
  have he' : exp W - 1 ≤ 2*W := by
    have hu := add_one_le_exp (-W)
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at hu
    apply le_of_mul_le_mul_left _ (show 0 < 1-W from by unfold W;linarith)
    unfold W at *
    have hn : 0 ≤ scale n b := by
      have := Cover.prem_nn b
      have := Cover.bill_nn n b 2 1 0
      unfold scale full Cover.subtotal expected
      positivity
    nlinarith
  have hx (t : Label n b) : ∑ G ∈ A, dirty (seen G b) t ≤ N*(4*W)/(2:ℝ)^(b.choose 2) := by
    rw [le_div_iff₀ (by positivity),sum_mul]
    have hc := (spread_sum A t hh).trans (mul_le_mul_of_nonneg_left
      ((sub_le_sub (exp_le_exp.mpr (step_bound g he t)) (le_refl 1)).trans he') (by positivity))
    have ht (G) (_ : G ∈ A) : dirty (seen G b) t * 2^(b.choose 2) ≤ 2*(spread t G-1) := by
      linarith [spread_bound t G]
    refine le_trans (sum_le_sum ht) ?_
    rw [← mul_sum]
    unfold N
    linarith
  unfold dirt
  rw [sum_comm]
  refine le_trans (sum_le_sum (fun t _ => hx t)) ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Zigzag.size,expected]
  unfold N W
  exact le_of_eq (by ring)
end Hazard
#print axioms Hazard.dirt_total

namespace Hazard
open Residue
variable {u b : ℕ → ℕ} {a v : ℝ} (h : Peak u b a)

include h
theorem scale_rate (ha : 1 ≤ a) : OrderAt u (fun i => scale (u i) (b i)) (a-2) := by
  have hh := Cover.subtotal_rate h (by decide : 2 ≤ 3) (le_refl 0)
  have hc := (Cover.prem_rate h).mul (Root.next h)
  have he := (hc.mul (h.small.add (OrderAt.fixed h.large zero_lt_one) h.large)).div h.amount
  push_cast at hh
  rw [zero_mul,zero_sub,max_eq_left (by linarith : a-2 ≥ -1)] at hh
  rw [max_self,show (0:ℝ)+(a-1)+0-a = -1 from by ring] at he
  simpa only [scale,full,max_eq_left (by linarith : a-2 ≥ -1)] using hh.add he h.large

set_option maxRecDepth 4096 in
theorem dirt_rare (ha : 1 ≤ a) (ha' : a ≤ 4/3) (hv : 2*a-2 < v) :
    rare (u := u) fun i => univ.filter (fun G : Graph (u i) =>
      (u i:ℝ)^v < dirt (seen G (b i))) := by
  have hs := scale_rate h ha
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
#print axioms Hazard.dirt_rare

end Response.Zigzag.Replica
end
