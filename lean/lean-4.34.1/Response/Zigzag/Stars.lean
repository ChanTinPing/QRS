module

public import Response.Zigzag.Bases
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Cover
open Residue
variable {n b : ℕ} {S T U : Block n} {B : Finset (Block n)}

def spread (B : Finset (Block n)) :=
  ∀ S ∈ B, ∀ T ∈ B, S ≠ T → (S ∩ T).card ≤ 3

theorem small_limited (h : spread B) (hc : B.card ≤ 4) : limited B := by
  refine ⟨h,fun S hs => ?_⟩
  have hh : neighbours S B ⊆ B.erase S := fun T ht =>
    mem_erase.mpr ⟨(mem_filter.mp ht).2.1,(mem_filter.mp ht).1⟩
  refine le_trans (card_le_card hh) ?_
  rw [card_erase_of_mem hs]
  omega

def p (b : ℕ) (S : Block n) := pay (premium b) S

theorem p_nn (b : ℕ) (S : Block n) : 0 ≤ p b S := by
  unfold p pay premium allowance
  positivity

theorem spoke (A : Finset (Graph n)) (b : ℕ) (S : Block n) :
    tally A (fun G => spread (bases b G) ∧ S ∈ bases b G ∧
      3 ≤ (neighbours S (bases b G)).card) ≤
      Fintype.card (Graph n) * p b S * (∑ T ∈ neighbours S (menu n b), p b T)^3 := by
  let D := neighbours S (menu n b)
  let W := Fintype.piFinset (fun _ : Fin 3 => D)
  let N := (Fintype.card (Graph n):ℝ)
  let w (f : Fin 3 → Block n) := N * p b S * ∏ i, p b (f i)
  let C (f : Fin 3 → Block n) := insert S (univ.image f)
  let q (f : Fin 3 → Block n) (G) :=
    Function.Injective f ∧ spread (bases b G) ∧ C f ⊆ bases b G
  have he (f) (hf : f ∈ W) : tally A (q f) ≤ w f := by
    by_cases h : ∃ G ∈ A, q f G
    · obtain ⟨G,_,hi,hs,hb⟩ := h
      have hh : spread (C f) := fun U hu V hv => hs U (hb hu) V (hb hv)
      have hc : (C f).card ≤ 4 := by
        refine le_trans (card_insert_le _ _) (Nat.add_le_add_right (card_image_le.trans ?_) _)
        simp
      have hn : S ∉ univ.image f := by
        intro h
        obtain ⟨i,_,he⟩ := mem_image.mp h
        exact (mem_filter.mp (Fintype.mem_piFinset.mp hf i)).2.1 he
      refine le_trans (tally_le A (fun G _ hg => hg.2.2)) (le_trans
        (payment A b (small_limited hh hc) (fun _ hu => (mem_base (hb hu)).1)) ?_)
      unfold C w N p
      rw [prod_insert hn,prod_image hi.injOn,mul_assoc]
    have hz : tally A (q f) = 0 := by
      unfold tally
      rw [(@Finset.filter_eq_empty_iff _ (q f) (fun _ => Classical.propDecidable _) A).mpr
        (fun G hG hq => h ⟨G,hG,hq⟩),card_empty,Nat.cast_zero]
    rw [hz]
    exact mul_nonneg (mul_nonneg (by unfold N; positivity) (p_nn _ _))
      (prod_nonneg fun _ _ => p_nn _ _)
  have hw : (∑ f ∈ W, w f) = N * p b S * (∑ T ∈ D, p b T)^3 := by
    unfold w W
    rw [← mul_sum,← prod_univ_sum,prod_const,card_univ,Fintype.card_fin]
  refine le_trans (tally_le A ?_) (le_trans (unions A W q w he) hw.le)
  rintro G _ ⟨hs,hg,hc⟩
  let L := neighbours S (bases b G)
  have hc' : Fintype.card (Fin 3) ≤ Fintype.card L := by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact hc
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hc'
  let f (i : Fin 3) := (g i).val
  have hx (i) : f i ∈ L := (g i).property
  refine ⟨f,Fintype.mem_piFinset.mpr ?_,Subtype.val_injective.comp g.injective,hs,?_⟩
  · intro i
    exact mem_filter.mpr ⟨(mem_base (mem_filter.mp (hx i)).1).1,(mem_filter.mp (hx i)).2⟩
  apply insert_subset hg
  exact image_subset_iff.mpr fun i _ => (mem_filter.mp (hx i)).1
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
variable {n b : ℕ} {S T U : Block n}

def mass (n b : ℕ) := 2*premium b * expected n b
def charge (n b : ℕ) := 2*premium b * bill n b 2 2 0

theorem prem_nn (b : ℕ) : 0 ≤ premium b := by unfold premium allowance; positivity

theorem mass_bound (he : expected n (b+1) ≤ expected n b) :
    ∑ S ∈ menu n b, p b S ≤ mass n b := by
  have hh := intensity_bound (∅ : Block n) (Nat.zero_le b) (prem_nn b) he
  simpa [intensity,labels,p,mass] using hh

theorem neighbour_bound (g : Good n b) (he : expected n (b+1) ≤ expected n b)
    (hb : 4 ≤ b) (hs : S ∈ menu n b) : ∑ T ∈ neighbours S (menu n b), p b T ≤ charge n b := by
  let R := powersetCard 2 S
  let f (U : Block n) := intensity (menu n b) (p b) U
  have hn (U) : 0 ≤ f U := sum_nonneg fun _ _ => p_nn _ _
  have hx : ∑ T ∈ neighbours S (menu n b), p b T ≤ ∑ U ∈ R, f U := by
    have hu : neighbours S (menu n b) ⊆ R.biUnion (labels (menu n b)) := by
      intro T ht
      obtain ⟨U,hu,hc⟩ := exists_subset_card_eq (mem_filter.mp ht).2.2
      exact mem_biUnion.mpr ⟨U,mem_powersetCard.mpr ⟨Subset.trans hu inter_subset_left,hc⟩,
        mem_filter.mpr ⟨(mem_filter.mp ht).1,Subset.trans hu inter_subset_right⟩⟩
    unfold f intensity labels
    simp only [sum_filter]
    rw [sum_comm]
    have hm : neighbours S (menu n b) ⊆ menu n b := filter_subset _ _
    have hi (U T : Block n) : 0 ≤ if U ⊆ T then p b T else 0 := by split; exact p_nn _ _;exact le_rfl
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hm (fun T _ _ => sum_nonneg fun U _ => hi U T))
    apply sum_le_sum
    intro T ht
    obtain ⟨U,hu,h'⟩ := mem_biUnion.mp (hu ht)
    refine le_trans ?_ (single_le_sum (fun V _ => hi V T) hu)
    rw [ite_eq_left (mem_filter.mp h').2]
  refine hx.trans ?_
  by_cases hh : R.Nonempty
  · obtain ⟨T,ht,hm⟩ := exists_max_image R f hh
    have hc := (mem_powersetCard.mp ht).2
    have hw := point g (le_refl 0) (by norm_num) (le_refl 0 |>.trans (by norm_num))
      (prem_nn b) he hc.ge (by omega : T.card+2 ≤ b)
    have hj : R.card ≤ (b+1).choose T.card := by
      unfold R
      rw [card_powersetCard,hc]
      have := size_options hs
      exact Nat.choose_mono _ (by omega)
    refine le_trans (sum_le_sum hm) ?_
    rw [sum_const,nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (hn T)) ?_
    have ha : 1 ≤ activity b 0 0 T := by
      simp only [activity,fee,ite_self,zero_mul,exp_zero,one_mul]
      exact one_le_pow₀ (by norm_num)
    exact le_trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (hn T) ha) (by positivity)) hw
  rw [not_nonempty_iff_eq_empty.mp hh,sum_empty]
  exact mul_nonneg (mul_nonneg (by norm_num) (prem_nn _)) (bill_nn _ _ _ _ _)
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
variable {n b : ℕ}

def stars (n b : ℕ) := univ.filter (fun G : Graph n => spread (bases b G) ∧
  ∃ S ∈ bases b G, 3 ≤ (neighbours S (bases b G)).card)

theorem star_bound (g : Good n b) (he : expected n (b+1) ≤ expected n b)
    (hb : 4 ≤ b) : fraction (stars n b) ≤ mass n b * charge n b ^ 3 := by
  let A := univ (α := Graph n)
  let N := (Fintype.card (Graph n):ℝ)
  let q (S : Block n) G := spread (bases b G) ∧ S ∈ bases b G ∧
    3 ≤ (neighbours S (bases b G)).card
  have hn : 0 ≤ N := by unfold N; positivity
  have hc : 0 ≤ charge n b := mul_nonneg (mul_nonneg (by norm_num) (prem_nn _)) (bill_nn _ _ _ _ _)
  have hs (S) (hs : S ∈ menu n b) : tally A (q S) ≤ N*p b S*charge n b^3 := by
    refine le_trans (spoke A b S) ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg (fun _ _ => p_nn _ _))
        (neighbour_bound g he hb hs) _) (mul_nonneg hn (p_nn _ _))
  have hh := unions A (menu n b) q _ hs
  rw [← sum_mul,← mul_sum] at hh
  rw [fraction,div_le_iff₀ (by positivity)]
  refine le_trans (le_trans ?_ hh) ?_
  · unfold stars tally
    apply Nat.cast_le.mpr
    apply card_le_card
    intro G hg
    obtain ⟨_,h,S,hs,h'⟩ := mem_filter.mp hg
    exact (@Finset.mem_filter _ (fun G => ∃ j ∈ menu n b, q j G) (fun _ => Classical.propDecidable _) A G).mpr
      ⟨mem_univ _,S,(mem_base hs).1,h,hs,h'⟩
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mass_bound he) hn) (pow_nonneg hc 3)) ?_
  unfold N
  exact le_of_eq (by ring)
end Cover

namespace Cover
open Residue
variable {u b : ℕ → ℕ} {a : ℝ} (h : Peak u b a)

def bad (n b : ℕ) := univ.filter (fun G : Graph n => ¬ limited (bases b G))

include h
theorem prem_rate : OrderAt u (fun i => premium (b i)) 0 := by
  simpa only [zero_add,premium] using
    (allow_rate h).mul (OrderAt.fixed h.large (by norm_num : (0:ℝ) < 2^9))

theorem charge_rate (ha : 0 ≤ a) :
    OrderAt u (fun i => charge (u i) (b i)) (a-2) := by
  have hh := OrderAt.fixed h.large (by norm_num : (0:ℝ) < 2)
  have he := (hh.mul (prem_rate h)).mul (bill_rate h (by decide : 2 ≤ 3) (le_refl 2) (le_refl 0))
  simpa [charge,max_eq_left (show a-2 ≥ -2 by linarith)] using he

theorem no_stars (ha : 0 ≤ a) (ha' : a < 3/2) :
    rare (u := u) fun i => stars (u i) (b i) := by
  have hh := OrderAt.fixed h.large (by norm_num : (0:ℝ) < 2)
  have he := (((hh.mul (prem_rate h)).mul h.amount).mul ((charge_rate h ha).nat 3)).zero
    h.large (by push_cast;linarith)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · exact Eventually.of_forall fun _ => fraction_nonneg _
  filter_upwards [starts h,falling h,h.big.eventually (eventually_ge_atTop 4)] with i hi hi' hb
  exact star_bound hi hi' (by exact_mod_cast hb)

theorem no_bad (ha : 0 ≤ a) (ha' : a < 3/2) :
    rare (u := u) fun i => bad (u i) (b i) := by
  have h₁ := no_clash h (le_refl 2) ha' (by push_cast;linarith)
  have h₂ := no_clash (Residue.shift h) (by decide : 1 ≤ 2) (by linarith) (by push_cast;linarith)
  refine rare.sub ((h₁.add h₂).add (no_stars h ha ha')) ?_
  refine Eventually.of_forall fun i G hg => ?_
  by_contra hb
  simp only [mem_union,not_or] at hb
  have hs : spread (bases (b i) G) := fun _ h _ h' => separate hb.1.1 hb.1.2 h h'
  apply (mem_filter.mp hg).2
  refine ⟨hs,fun S hS => ?_⟩
  by_contra! h
  exact hb.2 (mem_filter.mpr ⟨mem_univ _,hs,S,hS,h.le⟩)
end Cover
#print axioms Cover.no_bad

end Response.Zigzag.Replica
end
