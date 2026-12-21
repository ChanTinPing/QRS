module

public import ZigzagPlacementWindow
@[expose] public section

/-! An exponential placement bound with weight z for each contact,
limited to two charges per column. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

open Filter
variable {V U : Block n} {P : Finset (Block n)} {z : ℝ} {c : ℕ}

def limited (V U : Block n) (c : ℕ) :=
  (V ∩ U).powerset.filter fun S => S = ∅ ∨ S.card ∈ Ico 2 c

def pay (z : ℝ) (j : ℕ) := z ^ (min 2 (j.choose 2)) * (2:ℝ)^(j.choose 2)

private theorem factorial_payment {U : Block n} (hUV : U.card < V.card)
    (hp : P ∈ parts V b k) (S : P → Block n) (hs : ∀ i, S i ∈ limited V U c)
    (σ : Equiv.Perm V) (fit : fits S Subtype.val σ) :
    ((V.card - (univ.biUnion S).card).factorial : ℝ) ≤
      V.card.factorial * ∏ i, (1 / ((V.card - U.card : ℕ):ℝ))^(S i).card := by
  let z := (univ.biUnion S).card
  have hU : univ.biUnion S ⊆ U := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact (mem_powerset.mp (mem_filter.mp (hs i)).1).trans inter_subset_right hi
  have hz : z ≤ U.card := card_le_card hU
  have pair : (↑(univ : Finset P) : Set P).PairwiseDisjoint S := by
    intro i _ j _ hne
    exact disjoint_left.mpr fun x hx hy => disjoint_left.mp
      ((mem_filter.mp hp).2.2.2 i.val i.property j.val j.property
        (fun eq => hne (Subtype.ext eq))) (fit i x hx) (fit j x hy)
  have count : z = ∑ i, (S i).card := card_biUnion pair
  have price : (V.card-U.card)^z ≤ V.card.descFactorial z :=
    (Nat.pow_le_pow_left (by omega : V.card-U.card ≤ V.card+1-z) z).trans (Nat.pow_sub_le_descFactorial _ _)
  have pos : (0:ℝ) < (V.card-U.card:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hUV
  change ((V.card-z).factorial:ℝ) ≤ _
  rw [prod_pow_eq_pow_sum, ← count, one_div_pow, mul_one_div]
  refine (le_div_iff₀ (pow_pos pos _)).mpr ?_
  have h : ((V.card-z).factorial:ℝ) * ((V.card-U.card:ℕ):ℝ)^z ≤
      (V.card-z).factorial * (V.card.descFactorial z:ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast price) (by positivity)
  exact h.trans_eq (by exact_mod_cast Nat.factorial_mul_descFactorial (hz.trans hUV.le))


theorem census_bound (hUV : U.card < V.card) (hp : P ∈ parts V b k)
    (hz : 1 ≤ z) (Ω : Finset (Equiv.Perm V))
    (hΩ : ∀ σ ∈ Ω, 2 ≤ internalCount U P σ ∧ ∀ D ∈ rename σ.symm P, (D ∩ U).card < c) :
    z^2 * (∑ σ ∈ Ω, (2:ℝ)^internalCount U P σ) ≤
      V.card.factorial * ∏ D : P, factor (limited V U c) D.val.card (fun S => pay z S.card)
        (fun S => (1 / ((V.card - U.card : ℕ):ℝ))^S.card) := by
  let E := limited V U c
  let w (S : Block n) := pay z S.card
  let r (S : Block n) := (1 / ((V.card - U.card : ℕ):ℝ))^S.card
  have zp : 0 < z := zero_lt_one.trans_le hz
  have ha := average (A:=Unit) E (fun D : P => D.val) (fun _ => w)
    (fun _ => 1) (fun _ => r)
    (fun _ h => (mem_powerset.mp (mem_filter.mp h).1).trans inter_subset_left)
    (fun _ _ => by unfold w pay; positivity) (fun _ => zero_le_one)
    (fun _ _ => by unfold r; positivity)
    (fun S hs σ fit => by
      simpa only [Fintype.sum_unique, one_mul] using factorial_payment hUV hp S hs σ fit)
  simp only [Fintype.sum_unique, one_mul] at ha
  rw [mul_sum]
  refine le_trans ?_ ha
  have nn (D : P) (σ : Equiv.Perm V) : 0 ≤ localSum E D.val w σ := by
    refine sum_nonneg fun S _ => ?_
    split
    · unfold w pay; positivity
    · exact le_rfl
  refine (sum_le_sum (s:=Ω) (fun σ hσ => ?_)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun σ _ _ => prod_nonneg fun D _ => nn D σ)
  let A (D : Block n) := D.image (move σ.symm) ∩ U
  let f (D : Block n) := inside (A D)
  let g (D : P) := (A D.val).card.choose 2
  have hs : internal (rename σ.symm P) ∩ inside U ⊆ P.biUnion f := by
    intro e h
    obtain ⟨he,hH⟩ := mem_inter.mp h
    obtain ⟨W,hW,hu⟩ := mem_biUnion.mp he
    obtain ⟨D,hd,rfl⟩ := mem_image.mp hW
    refine mem_biUnion.mpr ⟨D,hd,?_⟩
    rw [show f D = _ from inside_inter _ _]
    exact mem_inter.mpr ⟨hu,hH⟩
  have hc : internalCount U P σ ≤ ∑ D : P, g D := by
    refine (card_le_card hs).trans ?_
    change _ ≤ ∑ D ∈ P.attach, (A D.val).card.choose 2
    rw [Finset.sum_attach P (fun D => (A D).card.choose 2)]
    simp_rw [← inside_size]
    exact card_biUnion_le
  have ht : 2 ≤ ∑ D : P, min 2 (g D) := by
    by_cases e : ∃ D, 2 ≤ g D
    · obtain ⟨D,hD⟩ := e
      have lt := single_le_sum (f:=fun j => min 2 (g j)) (fun _ _ => Nat.zero_le _) (mem_univ D)
      rwa [min_eq_left hD] at lt
    push Not at e
    simp_rw [fun D => min_eq_right (e D).le]
    exact (hΩ σ hσ).1.trans hc
  refine le_trans (b:=∏ D : P, w (A D.val)) ?_ ?_
  · unfold w pay
    rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum]
    exact mul_le_mul (pow_le_pow_right₀ hz ht) (pow_le_pow_right₀ (by norm_num) hc)
      (by positivity) (by positivity)
  apply prod_le_prod₀ (fun D _ => by unfold w pay; positivity)
  intro D _
  have pick (S : Block n) (he : S ∈ E) (hs : S ⊆ D.val.image (move σ.symm)) :
      w S ≤ localSum E D.val w σ := by
    unfold localSum
    refine le_trans ?_ (single_le_sum (fun T _ => ?_) he)
    · exact le_of_eq (ite_eq_left ((allows σ _ _).mpr hs)).symm
    split
    · unfold w pay; positivity
    · exact le_rfl
  by_cases le : 2 ≤ (A D.val).card
  · have hD := mem_powerset.mp (mem_filter.mp (mem_powerset.mp (mem_filter.mp hp).1 D.property)).1
    have sub : D.val.image (move σ.symm) ⊆ V := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact stable _ (hD hy)
    exact pick _ (mem_filter.mpr ⟨mem_powerset.mpr (inter_subset_inter sub (Subset.refl _)),
      Or.inr (mem_Ico.mpr ⟨le,(hΩ σ hσ).2 _ (mem_image.mpr ⟨_,D.property,rfl⟩)⟩)⟩) inter_subset_left
  have e : w (A D.val) = w ∅ := by
    simp [w,pay,Nat.choose_eq_zero_of_lt (lt_of_not_ge le)]
  rw [e]
  exact pick _ (mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),Or.inl rfl⟩) (empty_subset _)


end Response.Zigzag.Replica.FibreRepair
