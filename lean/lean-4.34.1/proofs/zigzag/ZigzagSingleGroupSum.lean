module

public import ZigzagTagOverlap
public import ZigzagCellActivityBounds
@[expose] public section

/-! A candidate label is sampled without replacement. Distinct traced
groups of the candidate receive their own falling-factorial budgets. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {X : Type} [DecidableEq X]

theorem containing_fraction_le {V S : Finset X} {b : ℕ} (h : b < V.card)
    (s : S ⊆ V) (sb : S.card ≤ b) :
    (((V.powersetCard b).filter (fun U => S ⊆ U)).card:ℝ)/V.card.choose b ≤
      (b.descFactorial S.card:ℝ)*((V.card-b:ℕ):ℝ)⁻¹^S.card := by
  have cnt : ((V.powersetCard b).filter (fun U => S ⊆ U)).card = (V.card-S.card).choose (b-S.card) := by
    convert containing_card s sb using 1
    congr 1
    ext U
    simp only [mem_filter,mem_powersetCard]
  rw [cnt]
  have pos : 0 < (V.card.choose b:ℝ) := by exact_mod_cast Nat.choose_pos h.le
  have den : 0 < ((V.card-b:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt h
  have f : (b.descFactorial S.card:ℝ)*(V.card.choose b:ℝ) =
      (V.card.descFactorial S.card:ℝ)*((V.card-S.card).choose (b-S.card):ℝ) := by
    simp only [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,mul_assoc]
    rw [mul_comm (b.choose S.card:ℝ),← Nat.cast_mul,Nat.choose_mul sb,Nat.cast_mul]
  have ds : (((V.card-b:ℕ):ℝ)^S.card) ≤ (V.card.descFactorial S.card:ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_left (by omega : V.card-b ≤ V.card+1-S.card) S.card).trans
      (Nat.pow_sub_le_descFactorial V.card S.card)
  rw [inv_pow,← div_eq_mul_inv]
  apply (div_le_div_iff₀ pos (pow_pos den _)).mpr
  rw [f]
  exact (mul_le_mul_of_nonneg_left ds (by positivity)).trans_eq (mul_comm _ _)

private theorem desc_mul_le (b m n : ℕ) : b.descFactorial (m+n) ≤ b.descFactorial m*b.descFactorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : b-(m+n) ≤ b-n := Nat.sub_le_sub_left (by omega) _
    simp only [Nat.add_succ,Nat.descFactorial_succ]
    exact (Nat.mul_le_mul h ih).trans_eq (by ring)

private theorem desc_sum_le {ι : Type} (A : Finset ι) (p : ι → ℕ) (b : ℕ) :
    b.descFactorial (∑ a ∈ A, p a) ≤ ∏ a ∈ A, b.descFactorial (p a) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    rw [sum_insert ha,prod_insert ha]
    exact (desc_mul_le b _ _).trans (Nat.mul_le_mul_left _ ih)

def groupCatalogue (P : Finset (Finset X)) (b : ℕ) : Finset (Finset X × Finset X) :=
  P.biUnion fun D => (D.powerset.filter (fun S => 2 ≤ S.card ∧ S.card < b)).image (D,·)

theorem mem_groupCatalogue {P : Finset (Finset X)} {b : ℕ} {D S : Finset X} :
    (D,S) ∈ groupCatalogue P b ↔ D ∈ P ∧ S ⊆ D ∧ 2 ≤ S.card ∧ S.card < b := by
  simp only [groupCatalogue,mem_biUnion,mem_image,mem_filter,mem_powerset,Prod.mk.injEq]
  constructor
  · rintro ⟨E,hE,T,⟨sub,card⟩,rfl,rfl⟩
    exact ⟨hE,sub,card⟩
  · rintro ⟨hD,sub,card⟩
    exact ⟨D,hD,S,⟨sub,card⟩,rfl,rfl⟩

set_option maxHeartbeats 1100000 in
theorem singleGroup_exponential (V : Finset X) (P Ω : Finset (Finset X)) {b : ℕ}
    (hb : b < V.card) (sub : Ω ⊆ V.powersetCard b)
    (dis : (P : Set (Finset X)).PairwiseDisjoint id)
    (proper : ∀ U ∈ Ω, ∀ D ∈ P, (D ∩ U).card < b)
    (w : ℕ → ℝ) (wn : ∀ j, 0 ≤ w j) (w1 : ∀ j < 2, w j = 1) :
    (∑ U ∈ Ω, ∏ D ∈ P, w (D ∩ U).card)/(V.card.choose b:ℝ) ≤
      exp (∑ c ∈ groupCatalogue P b,
        w c.2.card*(b.descFactorial c.2.card:ℝ)*(((V.card-b:ℕ):ℝ)⁻¹)^c.2.card) := by
  let C := groupCatalogue P b
  let p := (((V.card-b:ℕ):ℝ)⁻¹)
  let R (A : Finset (Finset X × Finset X)) := A.biUnion Prod.snd
  let good (A : Finset (Finset X × Finset X)) := (A : Set (Finset X × Finset X)).PairwiseDisjoint Prod.snd
  let charge (A : Finset (Finset X × Finset X)) := ∏ c ∈ A, w c.2.card
  let near (U : Finset X) := (P.filter (fun D => 2 ≤ (D ∩ U).card)).image (fun D => (D,D ∩ U))
  have near_mem (U : Finset X) (hU : U ∈ Ω) : near U ∈ C.powerset := by
    apply mem_powerset.mpr
    rintro ⟨D,S⟩ hc
    obtain ⟨E,hE,eq⟩ := mem_image.mp hc
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    obtain ⟨hD,hc⟩ := mem_filter.mp hE
    exact mem_groupCatalogue.mpr ⟨hD,inter_subset_left,hc,proper U hU E hD⟩
  have near_good (U : Finset X) : good (near U) := by
    intro c hc d hd ne
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hc
    obtain ⟨E,hE,rfl⟩ := mem_image.mp hd
    apply disjoint_of_subset_left inter_subset_left
    apply disjoint_of_subset_right inter_subset_left
    exact dis (mem_filter.mp hD).1 (mem_filter.mp hE).1 (fun e => ne (congrArg (fun D => (D,D∩U)) e))
  have near_sub (U : Finset X) : R (near U) ⊆ U := by
    intro v hv
    obtain ⟨c,hc,hm⟩ := mem_biUnion.mp hv
    obtain ⟨D,_,rfl⟩ := mem_image.mp hc
    exact (mem_inter.mp hm).2
  let M (A : Finset (Finset X × Finset X)) : ℝ :=
    ∏ c ∈ A, w c.2.card*(b.descFactorial c.2.card:ℝ)*p^c.2.card
  let H (A : Finset (Finset X × Finset X)) (U : Finset X) := good A ∧ R A ⊆ U
  have per (U : Finset X) (hU : U ∈ Ω) : (∏ D ∈ P, w (D∩U).card) ≤
      ∑ A ∈ C.powerset, if H A U then charge A else 0 := by
    have eq : charge (near U) = ∏ D ∈ P, w (D∩U).card := by
      unfold charge near
      rw [prod_image (fun a _ d _ e => congrArg Prod.fst e),prod_filter]
      refine prod_congr rfl fun D _ => ?_
      split
      · rfl
      · rename_i h
        exact (w1 _ (Nat.lt_of_not_ge h)).symm
    rw [← eq]
    have e := single_le_sum (f:=fun A => if H A U then charge A else 0)
      (fun A _ => by
        split
        · exact prod_nonneg (fun _ _ => wn _)
        · exact le_rfl) (near_mem U hU)
    rwa [ite_eq_left (show H (near U) U from ⟨near_good U,near_sub U⟩)] at e
  have ex : (∑ U ∈ Ω, ∏ D ∈ P, w (D∩U).card)/(V.card.choose b:ℝ) ≤
      ∑ A ∈ C.powerset, charge A*(((Ω.filter (H A)).card:ℝ)/V.card.choose b) := by
    refine (div_le_div_of_nonneg_right (sum_le_sum per) (by positivity)).trans_eq ?_
    rw [sum_comm,sum_div]
    refine sum_congr rfl fun A _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm,mul_div_assoc]
  refine ex.trans ((sum_le_sum (g:=M) fun A _ => ?_).trans ?_)
  · by_cases ne : (Ω.filter (H A)).Nonempty
    · obtain ⟨U,hU⟩ := ne
      have u := mem_filter.mp hU
      have disj := u.2.1
      have c := mem_powersetCard.mp (sub u.1)
      have rs := u.2.2.trans c.1
      have rb : (R A).card ≤ b := (card_le_card u.2.2).trans c.2.le
      have S : Ω.filter (H A) ⊆ (V.powersetCard b).filter (fun U => R A ⊆ U) := by
        intro D hD
        exact mem_filter.mpr ⟨sub (mem_filter.mp hD).1,(mem_filter.mp hD).2.2⟩
      have bound := (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card S)) (by positivity)).trans
        (containing_fraction_le hb rs rb)
      have point : (R A).card = ∑ j ∈ A, j.2.card := card_biUnion disj
      rw [point,← prod_pow_eq_pow_sum] at bound
      have desc : (b.descFactorial (∑ j ∈ A, j.2.card):ℝ) ≤ ∏ j ∈ A, (b.descFactorial j.2.card:ℝ) := by
        exact_mod_cast desc_sum_le A (fun j => j.2.card) b
      have dn : 0 ≤ ∏ j ∈ A, p^j.2.card := by unfold p; positivity
      refine (mul_le_mul_of_nonneg_left (bound.trans (mul_le_mul_of_nonneg_right desc dn))
        (prod_nonneg fun _ _ => wn _)).trans_eq ?_
      unfold M p
      simp only [prod_mul_distrib]
      ring
    · rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero,zero_div,mul_zero]
      exact prod_nonneg fun c _ => by positivity [wn c.2.card, inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) (V.card-b))]
  · unfold M
    let s (c : Finset X × Finset X) := w c.2.card*(b.descFactorial c.2.card:ℝ)*p^c.2.card
    have e : (∑ A ∈ C.powerset, ∏ c ∈ A, s c) = ∏ c ∈ C, (1+s c) := by
      symm
      simp_rw [add_comm (1:ℝ)]
      rw [prod_add]
      simp only [prod_const_one,mul_one]
    change (∑ A ∈ C.powerset, ∏ c ∈ A, s c) ≤ exp (∑ c ∈ C, s c)
    rw [e,exp_sum]
    exact prod_le_prod₀ (fun c _ => by unfold s p; positivity [wn c.2.card])
      (fun c _ => by linarith only [add_one_le_exp (s c)])

end Response.Zigzag.Replica.FibreRepair
