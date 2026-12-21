module

public import Response.Zigzag.Rates
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Cover
open Residue
variable {n b q k : ℕ}

def bare (U : Block n) (G : Graph n) := (inside U ∩ G.val).card ≤ 1

def choices (U : Block n) := insert (∅ : ER.Edges n) (powersetCard 1 (inside U))

theorem options {U : Block n} (hu : U.card ≤ b+1) : (choices U).card ≤ (b+2)^2 := by
  refine le_trans (card_insert_le _ _) ?_
  rw [card_powersetCard,Nat.choose_one_right,inside_size]
  have hh := Nat.choose_le_pow U.card 2
  have := Nat.pow_le_pow_left hu 2
  nlinarith

theorem choice {U : Block n} {G : Graph n} (h : bare U G) :
    inside U ∩ G.val ∈ choices U := by
  unfold bare at h
  rcases Nat.eq_zero_or_pos (inside U ∩ G.val).card with he|he
  · rw [card_eq_zero.mp he]
    exact mem_insert_self _ _
  exact mem_insert_of_mem (mem_powersetCard.mpr ⟨inter_subset_left,by omega⟩)

theorem thin (S : Finset (Graph n)) (E : ER.Edges n) (he : E ⊆ ER.pairs n)
    (r : ℕ) {p : Graph n → Prop} (hp : ∀ G ∈ S, p G → (E ∩ G.val).card ≤ r)
    (R : ER.Edges n) :
    tally S (fun G => p G ∧ E ∩ G.val = R) ≤
      Fintype.card (Graph n) * (2:ℝ)^r / 2^E.card := by
  let pred := fun G : Graph n => p G ∧ E ∩ G.val = R
  let T := @Finset.filter _ pred (fun _ => Classical.propDecidable _) S
  have splitT (G) (hg : G ∈ T) : G ∈ S ∧ p G ∧ E ∩ G.val = R := (@Finset.mem_filter _ pred (fun _ => Classical.propDecidable _) S G).mp hg
  by_cases hh : T.Nonempty
  · obtain ⟨G,hG⟩ := hh
    obtain ⟨hs,hg,hr⟩ := splitT G hG
    have hc : E.card ≤ r+(E \ R).card := by
      have := card_sdiff_add_card_eq_card (show R ⊆ E from hr ▸ inter_subset_left)
      have ht := hp G hs hg
      rw [hr] at ht
      omega
    have hx : (T.card:ℝ) ≤ ∑ G : Graph n, miss (E \ R) G := by
      rw [← mul_one (T.card:ℝ),← nsmul_eq_mul,← sum_const]
      refine le_trans (sum_le_sum (g := miss (E \ R)) ?_) (sum_le_sum_of_subset_of_nonneg
        (subset_univ _) (fun _ _ _ => by unfold miss;split <;> norm_num))
      intro G hG
      rw [miss,ite_eq_left]
      exact disjoint_left.mpr fun e he he' =>
        (mem_sdiff.mp he').2 ((splitT G hG).2.2 ▸ mem_inter.mpr ⟨(mem_sdiff.mp he').1,he⟩)
    rw [mass_miss (Subset.trans sdiff_subset he)] at hx
    refine le_trans hx ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hc) (by positivity)
  change (T.card:ℝ) ≤ _
  rw [not_nonempty_iff_eq_empty.mp hh,card_empty,Nat.cast_zero]
  positivity

end Cover

namespace Cover
open Residue
variable {n b q k : ℕ}

def allowance (b : ℕ) := (2:ℝ)*(b+2:ℝ)^2

theorem simultaneous (S : Finset (Graph n)) (f : I → Block n)
    (hf : ∀ i, (f i).card ≤ b+1) :
    tally S (fun G => ∀ i, bare (f i) G) ≤
      Fintype.card (Graph n) * allowance b ^ Fintype.card I /
      2^(univ.biUnion (fun i => inside (f i))).card := by
  let E := univ.biUnion (fun i => inside (f i))
  let T := Fintype.piFinset (fun i => choices (f i))
  let p (G : Graph n) := ∀ i, bare (f i) G
  let q (r : I → ER.Edges n) (G : Graph n) := p G ∧ E ∩ G.val = univ.biUnion r
  have he : E ⊆ ER.pairs n := by
    intro e hh
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hh
    exact inside_subset _ hi
  have he' (G : Graph n) : E ∩ G.val = univ.biUnion (fun i => inside (f i) ∩ G.val) := by
    ext e
    simp [E,exists_and_right]
  have hp (G) (_ : G ∈ S) (hg : p G) : (E ∩ G.val).card ≤ Fintype.card I := by
    rw [he']
    refine le_trans card_biUnion_le ((sum_le_sum (fun i _ => hg i)).trans ?_)
    simp
  have hs : (T.card:ℝ) ≤ ((b+2:ℝ)^2)^Fintype.card I := by
    have hh : T.card ≤ ((b+2)^2)^Fintype.card I := by
      unfold T
      rw [Fintype.card_piFinset,← card_univ,← prod_const]
      exact prod_le_prod fun i _ => options (hf i)
    exact_mod_cast hh
  refine le_trans (tally_le S ?_) (le_trans (unions S T q
    (fun _ => (Fintype.card (Graph n):ℝ)*2^Fintype.card I/2^E.card)
    (fun r _ => thin S E he _ hp _)) ?_)
  · intro G _ hg
    exact ⟨fun i => inside (f i) ∩ G.val,Fintype.mem_piFinset.mpr (fun i => choice (hg i)),
      hg,he' G⟩
  rw [sum_const,nsmul_eq_mul,allowance,mul_pow]
  refine le_trans (mul_le_mul_of_nonneg_right hs (by positivity)) ?_
  unfold E
  exact le_of_eq (by ring)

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
variable {n b q k d : ℕ} {S T U : Block n}

theorem duo (A : Finset (Graph n)) (hs : S.card ≤ b+1) (ht : T.card ≤ b+1) :
    tally A (fun G => bare S G ∧ bare T G) ≤
      (Fintype.card (Graph n):ℝ) * pay (allowance b) S *
        (activity b 0 0 (S ∩ T) * pay (allowance b) T) := by
  let f : Bool → Block n := fun i => if i then S else T
  have hh := simultaneous A f (b := b) (by intro i;cases i;exact ht;exact hs)
  have he : univ.biUnion (fun i => inside (f i)) = inside S ∪ inside T := by
    ext e
    simp [f]
  rw [he,Fintype.card_bool] at hh
  refine le_trans (tally_le A ?_) (hh.trans_eq ?_)
  · rintro G _ ⟨hg,hg'⟩ i
    cases i
    exact hg'
    exact hg
  have hc := card_union_add_card_inter (inside S) (inside T)
  rw [← inside_inter,inside_size,inside_size,inside_size] at hc
  simp only [activity,fee,ite_self,zero_mul,exp_zero,one_mul,pay]
  have hx := congrArg (fun z => (2:ℝ)^z) hc
  simp only [pow_add] at hx
  field_simp
  linear_combination -allowance b^2 * hx

end Cover


namespace Cover
open Residue
variable {n b q k d : ℕ} {S T U : Block n}
def clash (n b d : ℕ) := univ.filter (fun G : Graph n =>
  ∃ S ∈ powersetCard b (univ : Block n), ∃ T ∈ powersetCard b (univ : Block n),
    bare S G ∧ bare T G ∧ 3 ≤ (S ∩ T).card ∧ (S ∩ T).card + d ≤ b)

def conflict (n b d : ℕ) :=
  allowance b * expected n b * ((b+1:ℝ) * (2*allowance b * bill n b 3 d 0))

theorem clash_bound (g : Good n b) (he : expected n (b+1) ≤ expected n b) (d : ℕ) :
    fraction (clash n b d) ≤ conflict n b d := by
  let c := allowance b
  let R := powersetCard b (univ : Block n)
  let A := univ (α := Graph n)
  let N := (Fintype.card (Graph n):ℝ)
  let P (S : Block n) G := ∃ T ∈ R,
    bare S G ∧ bare T G ∧ 3 ≤ (S ∩ T).card ∧ (S ∩ T).card+d ≤ b
  let w := ((b+1:ℝ)*(2*c*bill n b 3 d 0))
  have hc : 0 ≤ c := by unfold c allowance; positivity
  have hc' (U : Block n) : 0 ≤ pay c U := by unfold pay; positivity
  have hN : 0 ≤ N := by unfold N; positivity
  have hw (S) (hs : S ∈ R) : tally A (P S) ≤ N * pay c S * w := by
    have hs' := Nat.le_succ_of_le (mem_powersetCard.mp hs).2.le
    let B := S.powerset.filter (fun U => 3 ≤ U.card ∧ U.card+d ≤ b)
    let Q (U : Block n) (T : Block n) G := T ∈ R ∧ bare S G ∧ bare T G ∧ S ∩ T = U
    have hx := truncated g (le_refl 0) (by norm_num) (by norm_num : (0:ℝ) ≤ 3) hc he hs' d 3
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (mul_nonneg hN (hc' S)))
    rw [mul_sum]
    refine le_trans (tally_le A ?_) (unions A B (fun U G => ∃ T ∈ labels (menu n b) U, Q U T G) _ ?_)
    · rintro G _ ⟨T,ht,hg,hg',h⟩
      exact ⟨S ∩ T,mem_filter.mpr ⟨mem_powerset.mpr inter_subset_left,h⟩,T,
        mem_filter.mpr ⟨mem_union_left _ ht,inter_subset_right⟩,ht,hg,hg',rfl⟩
    intro U _
    rw [intensityCost,intensity,mul_sum,mul_sum]
    refine unions A _ _ _ ?_
    intro T ht
    have ht' : T.card ≤ b+1 := by
      rcases mem_union.mp (mem_filter.mp ht).1 with h|h
      · exact Nat.le_succ_of_le (mem_powersetCard.mp h).2.le
      exact (mem_powersetCard.mp h).2.le
    by_cases h : S ∩ T = U
    · subst U
      exact le_trans (tally_le A fun G _ hg => ⟨hg.2.1,hg.2.2.1⟩) (duo A hs' ht')
    have hq : tally A (Q U T) = 0 := by
      unfold tally
      rw [(@Finset.filter_eq_empty_iff _ (Q U T) (fun _ => Classical.propDecidable _) A).mpr (fun _ _ hg => h hg.2.2.2),card_empty,Nat.cast_zero]
    rw [hq]
    exact mul_nonneg (mul_nonneg hN (hc' S)) (mul_nonneg (by unfold activity; positivity) (hc' T))
  have hp := unions A R P _ hw
  have hx : ∑ S ∈ R, pay c S = c * expected n b := by
    rw [sum_congr rfl (show ∀ S ∈ R, pay c S = c/(2:ℝ)^(b.choose 2) from
      fun S hs => by rw [pay,(mem_powersetCard.mp hs).2]),sum_const,nsmul_eq_mul]
    unfold R expected
    rw [card_powersetCard,card_univ,Fintype.card_fin]
    ring
  rw [← sum_mul,← mul_sum,hx] at hp
  rw [fraction,div_le_iff₀ (by positivity)]
  refine le_trans (le_trans ?_ hp) ?_
  · unfold clash tally
    apply Nat.cast_le.mpr
    apply card_le_card
    intro G hg
    exact (@Finset.mem_filter _ (fun i => ∃ j ∈ R, P j i) (fun _ => Classical.propDecidable _) A G).mpr (mem_filter.mp hg)
  unfold N conflict w c
  exact le_of_eq (by ring)
end Cover

namespace Cover
open Residue
variable {u b : ℕ → ℕ} {a : ℝ} (h : Peak u b a)

include h
theorem allow_rate : OrderAt u (fun i => allowance (b i)) 0 := by
  have hh := OrderAt.fixed h.large (by norm_num : (0:ℝ) < 2)
  simpa [allowance] using hh.mul (((h.small.add hh h.large).nat 2))

theorem conflict_rate {d : ℕ} (hd : d ≤ 2) :
    OrderAt u (fun i => conflict (u i) (b i) d) (a + max (a-3) (-(d:ℝ))) := by
  have hh := OrderAt.fixed h.large (by norm_num : (0:ℝ) < 2)
  have hc := allow_rate h
  have hm := bill_rate h (le_refl 3) hd (le_refl 0)
  have ho := h.small.add (OrderAt.fixed h.large zero_lt_one) h.large
  simpa [conflict] using (hc.mul h.amount).mul (ho.mul ((hh.mul hc).mul hm))

theorem falling : ∀ᶠ i in atTop, expected (u i) (b i+1) ≤ expected (u i) (b i) :=
  ((Root.next h).smaller h.amount h.large (by linarith)).mono fun _ he => he.le

theorem no_clash {d : ℕ} (hd : d ≤ 2) (ha : a < 3/2) (ha' : a < d) :
    rare (u := u) fun i => clash (u i) (b i) d := by
  have he := (conflict_rate h hd).zero h.large (by
    rcases le_total (a-3) (-(d:ℝ)) with hh|hh
    · rw [max_eq_right hh];linarith
    rw [max_eq_left hh];linarith)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · exact Eventually.of_forall fun _ => fraction_nonneg _
  filter_upwards [starts h,falling h] with i hi hi'
  exact clash_bound hi hi' d

end Cover
#print axioms Cover.no_clash

end Response.Zigzag.Replica
end
