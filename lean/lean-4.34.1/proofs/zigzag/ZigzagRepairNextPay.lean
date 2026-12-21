module

public import ZigzagRepairNextCensus
@[expose] public section

/-! Sum the tilted catalogue using the same falling factorial costs
as for the unrestricted placement activity. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

open Filter
variable {V U : Block n} {P : Finset (Block n)} {z : ℝ} {c : ℕ}

private theorem desc_sum_le (hp : P ∈ parts V b k) {c i : ℕ}
    (hcap : ∀ D ∈ P, D.card ≤ c) (hi : 0 < i) :
    (∑ D : P, D.val.card.descFactorial i) ≤ V.card * (c-1).descFactorial (i-1) := by
  obtain ⟨i,rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have total : (∑ D : P, D.val.card) = V.card := by
    obtain ⟨_,_,union,disj⟩ := mem_filter.mp hp
    change (∑ D ∈ P.attach, D.val.card) = V.card
    rw [sum_attach P (fun D => D.card), ← card_biUnion (fun D hD F hF ne => disj D hD F hF ne)]
    exact congrArg Finset.card union
  have row (D : P) : D.val.card.descFactorial (i+1) ≤ D.val.card * (c-1).descFactorial i := by
    cases hD : D.val.card with
    | zero =>
      rw [Nat.zero_descFactorial_succ, Nat.zero_mul]
    | succ r =>
      rw [Nat.succ_descFactorial_succ]
      apply Nat.mul_le_mul_left
      rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
      have hr : r ≤ c-1 := by have := hcap D.val D.property; omega
      exact Finset.prod_le_prod fun j _ => Nat.sub_le_sub_right hr j
  exact (sum_le_sum (s:=univ) (fun D _ => row D)).trans_eq (by rw [← sum_mul, total])


def paidGroupTerm (V U D : Block n) (z : ℝ) (j : ℕ) :=
  (U.card.choose j:ℝ) * (pay z j * (D.card.descFactorial j:ℝ) *
    (1 / ((V.card - U.card : ℕ):ℝ))^j)

private theorem paid_row (V U D : Block n) (hz : 0 < z) :
    factor (limited V U c) D.card (fun S => pay z S.card)
        (fun S => (1 / ((V.card - U.card : ℕ):ℝ))^S.card) ≤
      exp (∑ j ∈ Ico 2 c, paidGroupTerm V U D z j) := by
  let E := limited V U c
  have he : (∅ : Block n) ∈ E := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),Or.inl rfl⟩
  let F (j : ℕ) := pay z j * (D.card.descFactorial j:ℝ) * (1 / ((V.card - U.card : ℕ):ℝ))^j
  change (∑ S ∈ E, F S.card) ≤ _
  rw [← sum_erase_add _ _ he, show F (∅ : Block n).card = 1 by simp [F,pay]]
  refine (add_le_add_left ?_ _).trans (add_one_le_exp _)
  have within (S : Block n) (h : S ∈ E.erase ∅) : S.card ∈ Ico 2 c :=
    (mem_filter.mp (mem_erase.mp h).2).2.resolve_left (mem_erase.mp h).1
  rw [← sum_fiberwise_of_maps_to within]
  apply sum_le_sum
  intro j _
  have sub : (E.erase ∅).filter (fun S => S.card = j) ⊆ U.powersetCard j := by
    intro S h
    obtain ⟨hh,hj⟩ := mem_filter.mp h
    exact mem_powersetCard.mpr ⟨(mem_powerset.mp (mem_filter.mp (mem_erase.mp hh).2).1).trans
      inter_subset_right,hj⟩
  refine (sum_le_sum_of_subset_of_nonneg sub (fun S _ _ => by unfold F pay; positivity)).trans_eq ?_
  rw [sum_congr rfl (fun S h => congrArg F (mem_powersetCard.mp h).2),sum_const,
    nsmul_eq_mul,card_powersetCard]
  rfl

theorem paid_two (hUV : U.card < V.card) (hp : P ∈ parts V b k)
    (hb : 4 ≤ b) (hu : U.card = b) (hz : 1 ≤ z) (Ω : Finset (Equiv.Perm V))
    (hΩ : ∀ σ ∈ Ω, 2 ≤ internalCount U P σ ∧ ∀ D ∈ rename σ.symm P, (D ∩ U).card < b-1) :
    z^2 * (∑ σ ∈ Ω, (2:ℝ)^internalCount U P σ) ≤ V.card.factorial *
      exp (z*placementTerm V.card b (b-1) 2 + z^2*(∑ j ∈ Ico 3 (b-1),
        placementTerm V.card b (b-1) j)) := by
  have zp : 0 < z := zero_lt_one.trans_le hz
  refine (census_bound hUV hp hz Ω hΩ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hcap : ∀ D ∈ P, D.card ≤ b-1 := by
    intro D hd
    have r := (mem_Ico.mp (mem_filter.mp (mem_powerset.mp (mem_filter.mp hp).1 hd)).2).2
    omega
  refine le_trans (b:=∏ D : P, exp (∑ j ∈ Ico 2 (b-1), paidGroupTerm V U D.val z j)) ?_ ?_
  · exact prod_le_prod₀ (fun D _ => sum_nonneg fun S _ => by unfold pay; positivity)
      fun D _ => paid_row _ _ _ zp
  rw [← exp_sum,exp_le_exp,sum_comm]
  refine le_trans (b:=∑ j ∈ Ico 2 (b-1), z^(min 2 (j.choose 2))*placementTerm V.card b (b-1) j) ?_ ?_
  · apply sum_le_sum
    intro j hj
    have h := desc_sum_le hp hcap (show 0 < j from lt_of_lt_of_le (by norm_num) (mem_Ico.mp hj).1)
    have h' : (∑ D : P, (D.val.card.descFactorial j:ℝ)) ≤
        (V.card:ℝ)*((b-1-1).descFactorial (j-1):ℝ) := by exact_mod_cast h
    simp only [paidGroupTerm,pay,hu,← mul_sum,← sum_mul]
    unfold placementTerm
    convert mul_le_mul_of_nonneg_left h' (show 0 ≤ (b.choose j:ℝ)*z^(min 2 (j.choose 2))*
      (2:ℝ)^(j.choose 2)*(1 / ((V.card - b : ℕ):ℝ))^j by positivity) using 1 <;> ring
  rw [← insert_Ico_add_one_left_eq_Ico (by omega : 2 < b-1),sum_insert (by simp)]
  norm_num only [show (2:ℕ).choose 2 = 1 from rfl,show min 2 1 = 1 from rfl,pow_one]
  rw [mul_sum]
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [min_eq_left]
  exact (show 2 ≤ (3:ℕ).choose 2 by decide).trans (Nat.choose_mono 2 (mem_Ico.mp hj).1)


end Response.Zigzag.Replica.FibreRepair
