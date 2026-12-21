module

public import Response.Zigzag.Short
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Cover
open Residue
variable {n : ℕ}

def masks (S : Block n) := S.powerset.filter (fun T => 2 ≤ T.card)

def lists (S : Block n) := (masks S).powerset.filter (fun R => R.biUnion id = S)

def cost (w : Block n → ℝ) (S : Block n) :=
  ∑ R ∈ lists S, ∏ T ∈ R, w T

def row (S : Block n) (B : Finset (Block n)) :=
  (B.image (fun U => S ∩ U)).filter (fun T => 2 ≤ T.card)

theorem row_mem {S : Block n} {B : Finset (Block n)} {H : ER.Edges n}
    (hc : H ⊆ B.biUnion inside) (hs : Slots.points (Slots.marked H S) = S) :
    row S B ∈ lists S ∧ Slots.marked H S ⊆ (row S B).biUnion inside := by
  have he : row S B ⊆ masks S := by
    intro T ht
    obtain ⟨hh,hj⟩ := mem_filter.mp ht
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hh
    exact mem_filter.mpr ⟨mem_powerset.mpr inter_subset_left,hj⟩
  have hf : Slots.marked H S ⊆ (row S B).biUnion inside := by
    intro e hh
    obtain ⟨h,h'⟩ := mem_inter.mp hh
    obtain ⟨U,hu,hu'⟩ := mem_biUnion.mp (hc h')
    have hi : e ∈ inside (S ∩ U) := by rw [inside_inter];exact mem_inter.mpr ⟨h,hu'⟩
    have hh := card_pos.mpr (show (inside (S ∩ U)).Nonempty from ⟨e,hi⟩)
    rw [inside_size] at hh
    exact mem_biUnion.mpr ⟨S ∩ U,mem_filter.mpr ⟨mem_image_of_mem _ hu,
      le_of_not_gt (fun h => hh.ne' (Nat.choose_eq_zero_of_lt h))⟩,hi⟩
  refine ⟨mem_filter.mpr ⟨mem_powerset.mpr he,Subset.antisymm ?_ ?_⟩,hf⟩
  · intro x hx
    obtain ⟨T,ht,hx⟩ := mem_biUnion.mp hx
    exact mem_powerset.mp (mem_filter.mp (he ht)).1 hx
  intro x hx
  have hh : x ∈ Slots.points (Slots.marked H S) := by rw [hs];exact hx
  rcases mem_union.mp hh with h|h
  · obtain ⟨e,he,rfl⟩ := mem_image.mp h
    obtain ⟨T,ht,hT⟩ := mem_biUnion.mp (hf he)
    exact mem_biUnion.mpr ⟨T,ht,(mem_product.mp (mem_filter.mp hT).1).1⟩
  obtain ⟨e,he,rfl⟩ := mem_image.mp h
  obtain ⟨T,ht,hT⟩ := mem_biUnion.mp (hf he)
  exact mem_biUnion.mpr ⟨T,ht,(mem_product.mp (mem_filter.mp hT).1).2⟩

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
variable {n : ℕ}

def labels (B : Finset (Block n)) (T : Block n) := B.filter (fun U => T ⊆ U)

def moment (Ω : Finset (Graph n)) (B : Graph n → Finset (Block n)) (p : Block n → ℝ) :=
  ∀ (I : Type) [Fintype I] (f : I → Block n), Function.Injective f →
    Residue.tally Ω (fun G => ∀ i, f i ∈ B G) ≤
      Fintype.card (Graph n) * ∏ i, p (f i)

def intensity (B : Finset (Block n)) (p : Block n → ℝ) (T : Block n) :=
  ∑ U ∈ labels B T, p U

theorem assignment {Ω : Finset (Graph n)} {B : Graph n → Finset (Block n)}
    (U : Finset (Block n)) (hu : ∀ G ∈ Ω, B G ⊆ U)
    {p : Block n → ℝ} (hp : ∀ T, 0 ≤ p T) (hm : moment Ω B p)
    (R : Finset (Block n)) :
    Residue.tally Ω (fun G => ∃ f : R → Block n, Function.Injective f ∧
      ∀ i, f i ∈ labels (B G) i.val) ≤
      Fintype.card (Graph n) * ∏ T ∈ R, intensity U p T := by
  let A := Fintype.piFinset (fun i : R => labels U i.val)
  let q (f : R → Block n) (G : Graph n) := Function.Injective f ∧ ∀ i, f i ∈ B G
  let w (f : R → Block n) := (Fintype.card (Graph n):ℝ) * ∏ i, p (f i)
  have he (f) (_hf : f ∈ A) : Residue.tally Ω (q f) ≤ w f := by
    by_cases h : Function.Injective f
    · exact le_trans (tally_le Ω (fun _ _ hG => hG.2)) (hm R f h)
    have hh : Residue.tally Ω (q f) = 0 := by simp [Residue.tally,q,h]
    rw [hh]
    exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => hp _)
  have hh : (∑ f ∈ A, w f) = Fintype.card (Graph n) * ∏ T ∈ R, intensity U p T := by
    unfold w A intensity
    rw [← mul_sum,← prod_univ_sum]
    congr 1
    exact prod_attach _ (fun T => ∑ x ∈ labels U T, p x)
  rw [← hh]
  refine le_trans (tally_le Ω ?_) (unions Ω A q w he)
  rintro G hg ⟨f,hi,hf⟩
  refine ⟨f,Fintype.mem_piFinset.mpr ?_,hi,fun i => (mem_filter.mp (hf i)).1⟩
  intro i
  exact mem_filter.mpr ⟨hu G hg (mem_filter.mp (hf i)).1,(mem_filter.mp (hf i)).2⟩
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
variable {n : ℕ}

theorem partitioned {Ω : Finset (Graph n)} {B : Graph n → Finset (Block n)}
    (U : Finset (Block n)) (hu : ∀ G ∈ Ω, B G ⊆ U)
    {p : Block n → ℝ} (hp : ∀ T, 0 ≤ p T) (hm : moment Ω B p)
    (S : Block n) (w : Block n → ℝ) (hw : ∀ T, 0 ≤ w T)
    (f : Graph n → ℝ)
    (hf : ∀ G ∈ Ω, 0 < f G → row S (B G) ∈ lists S ∧ f G ≤ ∏ T ∈ row S (B G), w T) :
    ∑ G ∈ Ω, f G ≤ Fintype.card (Graph n) * cost (fun T => w T * intensity U p T) S := by
  let A (G : Graph n) := row S (B G)
  have he (G) (hG : G ∈ Ω) :
      f G ≤ ∑ R ∈ lists S, if A G = R then ∏ T ∈ R, w T else 0 := by
    have hn (R : Finset (Block n)) :
        0 ≤ if A G = R then ∏ T ∈ R, w T else 0 :=
      by split;exact prod_nonneg fun _ _ => hw _;exact le_rfl
    by_cases h : 0 < f G
    · obtain ⟨hl,hu'⟩ := hf G hG h
      refine le_trans ?_ (single_le_sum (fun R _ => hn R) hl)
      rw [ite_eq_left (show A G = row S (B G) from rfl)]
      exact hu'
    exact le_trans (le_of_not_gt h) (sum_nonneg (fun _ _ => hn _))
  apply (sum_le_sum he).trans
  rw [sum_comm,cost,mul_sum]
  apply sum_le_sum
  intro R _
  rw [← sum_filter,sum_const,nsmul_eq_mul,prod_mul_distrib,mul_left_comm,mul_comm (∏ T ∈ R, w T)]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun _ _ => hw _)
  refine le_trans ?_ (assignment U hu hp hm R)
  have he' : Residue.tally Ω (fun G => A G = R) =
      ((Ω.filter (fun G => A G = R)).card:ℝ) := by unfold Residue.tally; congr! 5
  rw [← he']
  apply tally_le
  intro G _ hh
  have hh' (i : R) : ∃ T ∈ B G, S ∩ T = i.val := by
    have h : i.val ∈ row S (B G) := by change i.val ∈ A G;rw [hh];exact i.property
    exact mem_image.mp (mem_filter.mp h).1
  choose t ht hl using hh'
  refine ⟨t,?_,fun i => mem_filter.mpr ⟨ht i,?_⟩⟩
  · intro i j h
    apply Subtype.ext
    rw [← hl i,← hl j,h]
  rw [← hl i]
  exact inter_subset_right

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

def fee (b : ℕ) (l h : ℝ) (T : Block n) :=
  if b-19 ≤ T.card then l else h

def activity (b : ℕ) (l h : ℝ) (T : Block n) :=
  exp (fee b l h T*T.card) * (2:ℝ)^(T.card.choose 2)

def rate (Y : Finset (Label n b)) (l h : ℝ) (S : Block n) :=
  if Short.near Y S then l else h

def costOf (Y : Finset (Label n b)) (l h : ℝ) (S : Block n) :=
  if Slots.points (Slots.marked (Zigzag.holes Y) S) = S then
    exp (rate Y l h S*S.card) * 2^(Slots.marked (Zigzag.holes Y) S).card else 0

def covers (Y : Finset (Label n b)) (B : Finset (Block n)) :=
  Zigzag.holes Y ⊆ B.biUnion inside ∧
  ∀ U ∈ B, ∃ t ∈ Y, (U \ t.val).card ≤ 1

theorem cheaper {Y : Finset (Label n b)} {B : Finset (Block n)}
    (hc : covers Y B) {l h : ℝ} (hh : l ≤ h) {S T : Block n} (ht : T ∈ row S B) :
    rate Y l h S ≤ fee b l h T := by
  unfold rate fee
  split_ifs with ha hb hb
  · exact le_rfl
  · exact hh
  · obtain ⟨U,hu,rfl⟩ := mem_image.mp (mem_filter.mp ht).1
    obtain ⟨t,hy,hs⟩ := hc.2 U hu
    apply (ha ⟨t,hy,?_⟩).elim
    have he := card_sdiff_add_card_inter (S ∩ U) t.val
    have hi := card_le_card (show (S ∩ U) \ t.val ⊆ U \ t.val from
      sdiff_subset_sdiff inter_subset_right (Subset.refl _))
    have hj := card_le_card (show S ∩ U ∩ t.val ⊆ S ∩ t.val from
      inter_subset_inter inter_subset_left (Subset.refl _))
    omega
  exact le_rfl

theorem average {Ω : Finset (Graph n)} {B : Graph n → Finset (Block n)}
    (U : Finset (Block n)) (hu : ∀ G ∈ Ω, B G ⊆ U)
    {p : Block n → ℝ} (hp : ∀ T, 0 ≤ p T) (hm : moment Ω B p)
    (hc : ∀ G ∈ Ω, covers (seen G b) (B G)) {l h : ℝ} (hl : 0 ≤ l) (hh : l ≤ h)
    (S : Block n) :
    ∑ G ∈ Ω, costOf (seen G b) l h S ≤
      Fintype.card (Graph n) * cost (fun T => activity b l h T * intensity U p T) S := by
  refine partitioned U hu hp hm S (activity b l h) (fun _ => by unfold activity;positivity) _ ?_
  intro G hG hpos
  unfold costOf at hpos ⊢
  split_ifs at hpos ⊢ with hs
  · obtain ⟨he,hf⟩ := row_mem (hc G hG).1 hs
    refine ⟨he,?_⟩
    let R := row S (B G)
    have hu' : S.card ≤ ∑ T ∈ R, T.card := by
      have hh' : (R.biUnion id).card ≤ ∑ T ∈ R, T.card := card_biUnion_le
      rw [(mem_filter.mp he).2] at hh'
      exact hh'
    unfold activity
    rw [prod_mul_distrib,← Real.exp_sum,prod_pow_eq_pow_sum]
    apply mul_le_mul _ _ (by positivity) (exp_pos _).le
    · rw [exp_le_exp]
      have hd : 0 ≤ rate (seen G b) l h S := by unfold rate;split;exact hl;exact hl.trans hh
      refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu') hd) ?_
      rw [Nat.cast_sum,mul_sum]
      exact sum_le_sum fun T ht => mul_le_mul_of_nonneg_right
        (cheaper (hc G hG) hh ht) (by positivity)
    apply pow_le_pow_right₀ (by norm_num)
    apply (card_le_card hf).trans
    simpa only [inside_size] using (show (R.biUnion inside).card ≤ ∑ T ∈ R, (inside T).card
      from card_biUnion_le)
  exact (lt_irrefl _ hpos).elim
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
variable {n : ℕ}

theorem partition_all (J : Block n) (w : Block n → ℝ) :
    ∑ S ∈ J.powerset, cost w S = ∏ T ∈ masks J, (1+w T) := by
  let m (R : Finset (Block n)) := R.biUnion id
  have hm : ∀ R ∈ (masks J).powerset, m R ∈ J.powerset := by
    intro R hR
    apply mem_powerset.mpr
    intro x hx
    obtain ⟨T,ht,hx⟩ := mem_biUnion.mp hx
    exact mem_powerset.mp (mem_filter.mp (mem_powerset.mp hR ht)).1 hx
  have he (S) (hs : S ∈ J.powerset) :
      lists S = (masks J).powerset.filter (fun R => m R = S) := by
    ext R
    rw [lists,mem_filter,mem_filter]
    constructor
    · rintro ⟨h,h'⟩
      refine ⟨mem_powerset.mpr ?_,h'⟩
      intro T ht
      obtain ⟨hi,hj⟩ := mem_filter.mp (mem_powerset.mp h ht)
      exact mem_filter.mpr ⟨mem_powerset.mpr
        ((mem_powerset.mp hi).trans (mem_powerset.mp hs)),hj⟩
    rintro ⟨h,rfl⟩
    refine ⟨mem_powerset.mpr ?_,rfl⟩
    intro T ht
    exact mem_filter.mpr ⟨mem_powerset.mpr (fun x hx =>
      mem_biUnion.mpr ⟨T,ht,hx⟩),(mem_filter.mp (mem_powerset.mp h ht)).2⟩
  have ht := Finset.prod_add w (fun _ => (1:ℝ)) (masks J)
  simp only [prod_const_one,mul_one,add_comm _ (1:ℝ)] at ht
  rw [ht,← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro S hs
  rw [cost,he S hs]

end Cover
namespace Cover
open Residue
variable {n : ℕ}

theorem cost_nn {w : Block n → ℝ} (hw : ∀ T, 0 ≤ w T) (S : Block n) :
    0 ≤ cost w S := sum_nonneg fun _ _ => prod_nonneg fun _ _ => hw _

theorem residual (J : Block n) (w : Block n → ℝ) (hw : ∀ T, 0 ≤ w T)
    (ht : ∑ T ∈ masks J, w T ≤ 1/2) :
    ∑ S ∈ J.powerset with 3 ≤ S.card, cost w S ≤
      2*(∑ T ∈ masks J, w T)^2 + ∑ T ∈ masks J with 3 ≤ T.card, w T := by
  let t := ∑ T ∈ masks J, w T
  change t ≤ 1/2 at ht
  let L := masks J
  have he : 1 + ∑ T ∈ L with T.card = 2, w T +
      ∑ S ∈ J.powerset with 3 ≤ S.card, cost w S ≤ ∑ S ∈ J.powerset, cost w S := by
    rw [add_comm,← sum_filter_add_sum_filter_not J.powerset (fun S => 3 ≤ S.card)]
    apply add_le_add le_rfl
    let B := L.filter (fun T => T.card = 2)
    have hsub : insert ∅ B ⊆ J.powerset.filter (fun S => ¬3 ≤ S.card) := by
      intro S hs
      rcases mem_insert.mp hs with rfl|hs
      · simp
      obtain ⟨hl,hh⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨(mem_filter.mp hl).1,by omega⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun S _ _ => cost_nn hw S))
    rw [sum_insert (by simp [B])]
    apply add_le_add
    · have h0 : (∅ : Finset (Block n)) ∈ lists (∅ : Block n) :=
        mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp⟩
      exact le_trans (by simp) (single_le_sum
        (f := fun R => ∏ T ∈ R, w T) (fun _ _ => prod_nonneg fun _ _ => hw _) h0)
    apply sum_le_sum
    intro S hs
    have hh := (mem_filter.mp hs).2
    have hx : ({S} : Finset (Block n)) ∈ lists S := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr
        (mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hh.ge⟩)),by simp⟩
    exact le_trans (by simp) (single_le_sum
      (f := fun R => ∏ T ∈ R, w T) (fun _ _ => prod_nonneg fun _ _ => hw _) hx)
  have hh : ∑ S ∈ J.powerset, cost w S ≤ exp t := by
    rw [partition_all]
    unfold t
    rw [Real.exp_sum]
    exact prod_le_prod₀ (fun i _ => add_nonneg zero_le_one (hw i))
      (fun i _ => by linarith [add_one_le_exp (w i)])
  have hu : exp t ≤ 1+t+2*t^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 1-t by linarith)
    have hx := add_one_le_exp (-t)
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at hx
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1-2*t by linarith)]
  have he' : (L.filter (fun T => ¬T.card = 2)) = L.filter (fun T => 3 ≤ T.card) := by
    ext T
    simp only [mem_filter]
    by_cases h : T ∈ L
    · have h' := (mem_filter.mp h).2
      simp only [h,true_and];omega
    simp [h]
  have hs := sum_filter_add_sum_filter_not L (fun T => T.card = 2) w
  rw [he'] at hs
  change _ ≤ 2*t^2 + ∑ T ∈ L with 3 ≤ T.card, w T
  change _ = t at hs
  linarith
end Cover
namespace Cover
open Residue
variable {n j : ℕ}

theorem extend (S : Block n) (j : ℕ) :
    ((powersetCard j (univ : Block n)).filter (fun J => S ⊆ J)).card =
      (n-S.card).choose (j-S.card) * (if S.card ≤ j then 1 else 0) := by
  by_cases h : S.card ≤ j
  · rw [ite_eq_left h,mul_one]
    have he : (powersetCard (j-S.card) Sᶜ).image (S ∪ ·) =
        (powersetCard j (univ : Block n)).filter (fun J => S ⊆ J) := by
      ext J
      rw [mem_image,mem_filter,mem_powersetCard]
      constructor
      · rintro ⟨U,hu,rfl⟩
        obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
        have hd : Disjoint S U := disjoint_left.mpr fun x hx hx' => mem_compl.mp (hs hx') hx
        rw [card_union_of_disjoint hd,hc,Nat.add_sub_of_le h]
        exact ⟨⟨subset_univ _,rfl⟩,subset_union_left⟩
      rintro ⟨⟨_,hc⟩,hs⟩
      refine ⟨J \ S,mem_powersetCard.mpr ⟨?_,?_⟩,union_sdiff_of_subset hs⟩
      · exact fun _ hh => mem_compl.mpr (mem_sdiff.mp hh).2
      rw [card_sdiff_of_subset hs,hc]
    rw [← he,card_image_of_injOn,card_powersetCard,card_compl,Fintype.card_fin]
    intro U hu W hw hh
    have hu' := (mem_powersetCard.mp hu).1
    have hw' := (mem_powersetCard.mp hw).1
    ext x
    by_cases hx : x ∈ S
    · exact iff_of_false (fun h => mem_compl.mp (hu' h) hx) (fun h => mem_compl.mp (hw' h) hx)
    change S ∪ U = S ∪ W at hh
    have h' : x ∈ S ∪ U ↔ x ∈ S ∪ W := by rw [hh]
    simpa [hx] using h'
  rw [ite_eq_right h,mul_zero,card_eq_zero]
  exact eq_empty_of_forall_notMem fun J hJ => h ((card_le_card (mem_filter.mp hJ).2).trans_eq
    (mem_powersetCard.mp (mem_filter.mp hJ).1).2)

end Cover
namespace Cover
open Residue
variable {n j : ℕ}

theorem ratio (S : Block n) (j : ℕ) (hn : 0 < n) :
    (n.choose j:ℝ) * ((j.descFactorial S.card:ℝ) / n^S.card) ≤
      ((powersetCard j (univ : Block n)).filter (fun J => S ⊆ J)).card := by
  rw [extend]
  by_cases h : S.card ≤ j
  · rw [ite_eq_left h,mul_one,← mul_div_assoc,div_le_iff₀ (by positivity)]
    have he : n.choose j * j.descFactorial S.card =
        (n-S.card).choose (j-S.card) * n.descFactorial S.card := by
      rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
        mul_left_comm, Nat.choose_mul h]
      ring
    exact_mod_cast he.trans_le (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _))
  simp [h,Nat.descFactorial_of_lt (not_le.mp h)]

theorem slots (hn : 0 < n) (hj : j ≤ n) (f : Block n → ℝ) (hf : ∀ S, 0 ≤ f S)
    {t : ℝ} (h : ∀ J : Block n, J.card = j → ∑ S ∈ J.powerset, f S ≤ t) :
    ∑ S : Block n, ((j.descFactorial S.card:ℝ) / n^S.card) * f S ≤ t := by
  let L := powersetCard j (univ : Block n)
  have he (J : Block n) :
      ∑ S : Block n, (if S ⊆ J then f S else 0) = ∑ S ∈ J.powerset, f S := by
    rw [← sum_filter]
    congr 1
    ext S
    simp
  have hh : 0 < (n.choose j:ℝ) := by exact_mod_cast Nat.choose_pos hj
  apply le_of_mul_le_mul_left _ hh
  rw [mul_sum]
  calc
    _ ≤ ∑ S : Block n, ∑ J ∈ L, if S ⊆ J then f S else 0 := by
      apply sum_le_sum
      intro S _
      rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (ratio S j hn) (hf S)
    _ ≤ _ := by
      rw [sum_comm]
      have hc : L.card = n.choose j := by simp [L]
      rw [← hc,← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun J hJ => (he J).trans_le (h J (mem_powersetCard.mp hJ).2)

end Cover
namespace Cover
open Residue
variable {n b j : ℕ} {l h : ℝ}

def tail (Y : Finset (Label n b)) (l h : ℝ) (j : ℕ) :=
  ∑ S ∈ (univ : Finset (Block n)).filter (fun S => 3 ≤ S.card),
    ((j.descFactorial S.card:ℝ) / n^S.card) * costOf Y l h S

theorem total {Ω : Finset (Graph n)} {B : Graph n → Finset (Block n)}
    (U : Finset (Block n)) (hu : ∀ G ∈ Ω, B G ⊆ U)
    {p : Block n → ℝ} (hp : ∀ T, 0 ≤ p T) (hm : moment Ω B p)
    (hc : ∀ G ∈ Ω, covers (seen G b) (B G)) (hl : 0 ≤ l) (hh : l ≤ h)
    (hn : 0 < n) (hj : j ≤ n) {t : ℝ}
    (ht : ∀ J : Block n, J.card = j →
      let w := fun T => activity b l h T * intensity U p T
      (∑ T ∈ masks J, w T) ≤ 1/2 ∧
        2*(∑ T ∈ masks J, w T)^2 + (∑ T ∈ masks J with 3 ≤ T.card, w T) ≤ t) :
    ∑ G ∈ Ω, tail (seen G b) l h j ≤ Fintype.card (Graph n) * t := by
  let w := fun T => activity b l h T * intensity U p T
  have hw (T) : 0 ≤ w T := mul_nonneg (by unfold activity;positivity)
    (sum_nonneg fun _ _ => hp _)
  have he := slots hn hj (fun S => if 3 ≤ S.card then cost w S else 0)
    (fun S => by split; exact cost_nn hw S;exact le_rfl) (t := t) (by
      intro J hJ
      rw [← sum_filter]
      exact (residual J w hw (ht J hJ).1).trans (ht J hJ).2)
  simp only [mul_ite,mul_zero,← sum_filter] at he
  unfold tail
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro S _
  rw [← mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (average U hu hp hm hc hl hh S) (by positivity)

end Cover
#print axioms Cover.total

end Response.Zigzag.Replica
end
