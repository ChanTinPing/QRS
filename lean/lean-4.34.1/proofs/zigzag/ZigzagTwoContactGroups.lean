module

public import ZigzagSingleGroupSum
public import ZigzagCellActivityRates
@[expose] public section

/-! A single candidate that meets at least two forced pairs receives
two powers of the charging parameter. Full-cap groups are excluded. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {X : Type} [DecidableEq X]

def groupContacts (P : Finset (Finset X)) (U : Finset X) : ℕ := ∑ D ∈ P, (D ∩ U).card.choose 2

private theorem two_min_contacts {ι : Type} (P : Finset ι) (g : ι → ℕ) (h : 2 ≤ ∑ D ∈ P, g D) :
    2 ≤ ∑ D ∈ P, min 2 (g D) := by
  by_cases e : ∃ D ∈ P, 2 ≤ g D
  · obtain ⟨D,hD,gD⟩ := e
    have le := single_le_sum (f:=fun j => min 2 (g j)) (fun _ _ => Nat.zero_le _) hD
    rwa [min_eq_left gD] at le
  have e' (D : ι) (hD : D ∈ P) : min 2 (g D) = g D := min_eq_right (by
    have : ¬ 2 ≤ g D := fun n => e ⟨D,hD,n⟩
    omega)
  rwa [sum_congr rfl e']

omit [DecidableEq X] in
private theorem group_slots_bound (P : Finset (Finset X)) {x b j : ℕ} (hj : 0 < j)
    (cap : ∀ D ∈ P, D.card ≤ b) (total : ∑ D ∈ P, D.card ≤ x) :
    ((∑ D ∈ P, D.card.choose j)*b.descFactorial j : ℕ) ≤
      b.choose j * x * (b-1).descFactorial (j-1) := by
  have point (D : Finset X) (hd : D ∈ P) : D.card.descFactorial j ≤ D.card*(b-1).descFactorial (j-1) := by
    obtain ⟨J,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    cases e : D.card with
    | zero => simp [Nat.descFactorial_succ]
    | succ d =>
      rw [Nat.succ_descFactorial_succ,Nat.succ_sub_one]
      apply Nat.mul_le_mul_left
      simp only [Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.mul_le_mul_left _ (Nat.choose_mono _ (by have hc := cap D hd; omega))
  rw [Nat.descFactorial_eq_factorial_mul_choose,← mul_assoc,mul_comm (∑ D ∈ P, D.card.choose j),mul_sum]
  calc
    _ = (∑ D ∈ P, D.card.descFactorial j)*b.choose j := by
      congr 1
      exact sum_congr rfl fun D _ => by rw [Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ (∑ D ∈ P, D.card*(b-1).descFactorial (j-1))*b.choose j :=
      Nat.mul_le_mul_right _ (sum_le_sum point)
    _ ≤ _ := by
      rw [← sum_mul]
      exact (Nat.mul_le_mul_right (b.choose j) (Nat.mul_le_mul_right _ total)).trans_eq (by ring)

private theorem groupCatalogue_sum_size (P : Finset (Finset X)) (b j : ℕ) (w : ℕ → ℝ) :
    (∑ c ∈ (groupCatalogue P b).filter (fun c => c.2.card = j), w c.2.card) =
      if 2 ≤ j ∧ j < b then (∑ D ∈ P, (D.card.choose j:ℝ))*w j else 0 := by
  rw [sum_filter,groupCatalogue,sum_biUnion]
  · by_cases h : 2 ≤ j ∧ j < b
    · rw [ite_eq_left h,sum_mul]
      refine sum_congr rfl fun D _ => ?_
      rw [sum_image (fun s _ t _ e => congrArg Prod.snd e),← sum_filter]
      have e : ((D.powerset.filter fun S => 2 ≤ S.card ∧ S.card < b).filter fun S => (D,S).2.card = j) =
          D.powersetCard j := by
        ext S
        simp only [mem_filter,mem_powerset,mem_powersetCard]
        exact ⟨fun q => ⟨q.1.1,q.2⟩,fun q => ⟨⟨q.1,q.2.symm ▸ h⟩,q.2⟩⟩
      rw [e]
      rw [sum_congr rfl (fun S hS => congrArg w (mem_powersetCard.mp hS).2)]
      rw [sum_const,nsmul_eq_mul,card_powersetCard]
    · rw [ite_eq_right h]
      apply sum_eq_zero
      intro D _
      rw [sum_image (fun s _ t _ e => congrArg Prod.snd e)]
      apply sum_eq_zero
      intro S hS
      refine ite_eq_right ?_
      intro e
      exact h (e ▸ (mem_filter.mp hS).2)
  · intro D _ E _ neq
    refine disjoint_left.mpr fun c hc he => ?_
    obtain ⟨S,_,rfl⟩ := mem_image.mp hc
    obtain ⟨T,_,e⟩ := mem_image.mp he
    exact neq (congrArg Prod.fst e).symm

set_option maxHeartbeats 950000 in
theorem twoContactGroup_average (PΩ : Finset X) (P Ω : Finset (Finset X)) {b : ℕ}
    (hP : b < PΩ.card) (hb : 3 ≤ b) (chart : Ω ⊆ PΩ.powersetCard b)
    (cap : ∀ D ∈ P, D.card ≤ b) (total : ∑ D ∈ P, D.card ≤ PΩ.card)
    (dis : (P : Set (Finset X)).PairwiseDisjoint id)
    (proper : ∀ U ∈ Ω, ∀ D ∈ P, (D ∩ U).card < b)
    (hits : ∀ U ∈ Ω, 2 ≤ groupContacts P U) {chargeScale : ℝ} (chargeScale1 : 1 ≤ chargeScale) :
    (∑ U ∈ Ω, (2:ℝ)^groupContacts P U)/(PΩ.card.choose b:ℝ) ≤
      exp (chargeScale*placementTerm PΩ.card b b 2+chargeScale^2*(∑ j ∈ Ico 3 b, placementTerm PΩ.card b b j))/chargeScale^2 := by
  let w (j : ℕ) := chargeScale^(min 2 (j.choose 2))*(2:ℝ)^(j.choose 2)
  have chargeScalepos : 0 < chargeScale := zero_lt_one.trans_le chargeScale1
  have w1 (j : ℕ) (hj : j < 2) : w j = 1 := by unfold w; rw [Nat.choose_eq_zero_of_lt hj]; simp
  have enter := singleGroup_exponential PΩ P Ω hP chart dis proper w (fun j => by unfold w; positivity) w1
  have e (U : Finset X) (hU : U ∈ Ω) : chargeScale^2*(2:ℝ)^groupContacts P U ≤ ∏ D ∈ P, w (D ∩ U).card := by
    unfold w groupContacts
    rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ chargeScale1 (two_min_contacts _ _ (hits U hU))) (by positivity)
  apply (le_div_iff₀ (sq_pos_of_pos chargeScalepos)).mpr
  rw [mul_comm,← mul_div_assoc,mul_sum]
  refine ((div_le_div_of_nonneg_right (sum_le_sum e) (by positivity)).trans enter).trans ?_
  apply exp_le_exp.mpr
  let f (j : ℕ) := w j*(b.descFactorial j:ℝ)*(((PΩ.card-b:ℕ):ℝ)⁻¹)^j
  have block : (∑ c ∈ groupCatalogue P b, f c.2.card) =
      ∑ j ∈ Ico 2 b, ∑ c ∈ (groupCatalogue P b).filter (fun c => c.2.card = j), f c.2.card := by
    symm
    apply sum_fiberwise_of_maps_to
    rintro ⟨D,S⟩ h
    exact mem_Ico.mpr (mem_groupCatalogue.mp h).2.2
  change (∑ c ∈ groupCatalogue P b, f c.2.card) ≤ _
  rw [block]
  simp_rw [groupCatalogue_sum_size P b]
  have bound (j : ℕ) (hj : j ∈ Ico 2 b) :
      (if 2 ≤ j ∧ j < b then (∑ D ∈ P, (D.card.choose j:ℝ))*f j else 0) ≤
        chargeScale^(min 2 (j.choose 2))*placementTerm PΩ.card b b j := by
    have H := mem_Ico.mp hj
    rw [ite_eq_left H]
    have slots := group_slots_bound P (by omega : 0 < j) cap total
    have slots' : (∑ D ∈ P, (D.card.choose j:ℝ))*(b.descFactorial j:ℝ) ≤
        (b.choose j:ℝ)*PΩ.card*((b-1).descFactorial (j-1):ℝ) := by exact_mod_cast slots
    unfold f w placementTerm
    rw [one_div]
    convert mul_le_mul_of_nonneg_right slots' (show 0 ≤ chargeScale^(min 2 (j.choose 2))*(2:ℝ)^(j.choose 2)*
        (((PΩ.card-b:ℕ):ℝ)⁻¹)^j by positivity) using 1 <;> ring
  refine (sum_le_sum bound).trans_eq ?_
  rw [← insert_Ico_add_one_left_eq_Ico (by omega : 2 < b),sum_insert (by simp)]
  norm_num only [show (2:ℕ).choose 2 = 1 from rfl,show min 2 1 = 1 from rfl,pow_one]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [min_eq_left]
  exact (show 2 ≤ (3:ℕ).choose 2 by decide).trans (Nat.choose_mono 2 (mem_Ico.mp hj).1)

end Response.Zigzag.Replica.FibreRepair
