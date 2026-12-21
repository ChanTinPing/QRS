module

public import CriticalQueryTrueBatchKernel
public import Mathlib.Data.Nat.Choose.Bounds
@[expose] public section

/-!
# True fixed-size conditional factorial moments of small retained sets
This is not an iid approximation. Conditional success probabilities
only decrease while revealing a prescribed all-positive set. Summing
those positive witnesses gives exactly the binomial factorial moment.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem true_force_positive_bit (U : Finset V) (k : ℕ) (x : V)
    (hx : x∈U) (hk : k≤U.card) (f : Finset V→ℝ) :
    sliceMean U k (fun S => if x∈S then f (S.erase x) else 0) =
      ((k:ℝ)/U.card)*sliceMean (U.erase x) (k-1) f := by
  have hh := sliceMean_head U k x hx hk (fun b S => if b then f S else 0)
  simp only [Fintype.sum_bool,Bool.false_eq_true,if_false,if_true,yesOf,card_singleton] at hh
  have hzero (j : ℕ) : sliceMean (U.erase x) j (fun _ => (0:ℝ))=0 := by simp [sliceMean]
  simp only [hzero,mul_zero,add_zero,zero_add] at hh
  rw [← hh]
  apply congrArg (sliceMean U k)
  funext S
  by_cases hx : x∈S <;> simp [hx]

theorem decreasing_conditional_quota (U : Finset V) (k : ℕ) (x : V)
    (hx : x∈U) (hk : k+1≤U.card) :
    (k:ℝ)/(U.erase x).card≤((k:ℝ)+1)/U.card := by
  by_cases h : (U.erase x).card=0
  · simp only [h,Nat.cast_zero,div_zero]
    positivity
  · have he : (U.erase x).card+1=U.card := card_erase_add_one hx
    have h1 : (0:ℝ)<(U.erase x).card := by exact_mod_cast Nat.pos_of_ne_zero h
    have h2 : (0:ℝ)<U.card := by exact_mod_cast Nat.zero_lt_of_lt (Nat.lt_of_succ_le hk)
    have hh : (k:ℝ)≤(U.erase x).card := by exact_mod_cast (show k≤(U.erase x).card by omega)
    have he' : ((U.erase x).card:ℝ)+1=U.card := by exact_mod_cast he
    rw [div_le_div_iff₀ h1 h2]
    nlinarith

theorem all_positive_slice_le (F U : Finset V) (k : ℕ) (hFU : F⊆U) (hk : k≤U.card) :
    sliceMean U k (fun S => if F⊆S then (1:ℝ) else 0) ≤ (((k:ℝ)/U.card)^F.card) := by
  induction F using Finset.induction_on generalizing U k with
  | empty => simp [sliceMean_one _ _ hk]
  | @insert x F hx ih =>
    have hxU := hFU (mem_insert_self _ _)
    have hFU' : F⊆U.erase x := by
      intro y hy
      exact mem_erase.mpr ⟨fun h => hx (h ▸ hy),hFU (mem_insert_of_mem hy)⟩
    cases k with
    | zero =>
      unfold sliceMean
      have he (S : Finset V) (hS : S∈U.powersetCard 0) : ¬(insert x F)⊆S := by
        intro hm
        have hS' := (mem_powersetCard.mp hS).2
        rw [card_eq_zero.mp hS'] at hm
        simpa using hm (mem_insert_self _ _)
      rw [sum_eq_zero fun S hS => if_neg (he S hS),zero_div]
      positivity
    | succ k =>
      have hf (S : Finset V) : (if (insert x F)⊆S then (1:ℝ) else 0) =
          if x∈S then (if F⊆S.erase x then 1 else 0) else 0 := by
        have hFE : F⊆S.erase x ↔ F⊆S := by
          constructor
          · exact fun ha => ha.trans (erase_subset _ _)
          · intro ha y hy
            exact mem_erase.mpr ⟨fun h => hx (h ▸ hy),ha hy⟩
        by_cases hxS : x∈S <;> simp [insert_subset_iff,hxS,hFE]
      rw [show (fun S => if (insert x F)⊆S then (1:ℝ) else 0) =
        (fun S => if x∈S then (if F⊆S.erase x then 1 else 0) else 0) from funext hf]
      rw [true_force_positive_bit U (k+1) x hxU hk (fun S => if F⊆S then 1 else 0),
        card_insert_of_not_mem hx]
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
      have hsmall : k≤(U.erase x).card := by
        have h := card_erase_add_one hxU
        omega
      have h1 := ih (U.erase x) k hFU' hsmall
      have h2 := pow_le_pow_left₀ (by positivity : 0≤(k:ℝ)/(U.erase x).card)
        (decreasing_conditional_quota U k x hxU hk) F.card
      exact (mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)).trans_eq (mul_comm _ _)

theorem true_hypergeom_factorial_cap (U F : Finset V) (k j : ℕ)
    (hFU : F⊆U) (hk : k≤U.card) :
    sliceMean U k (fun S => ((S∩F).card.choose j:ℝ)) ≤
      (((F.card:ℝ)*((k:ℝ)/U.card))^j)/(j.factorial:ℝ) := by
  classical
  have he (S : Finset V) :
      ((S∩F).card.choose j:ℝ) = ∑ A∈F.powersetCard j, if A⊆S then 1 else 0 := by
    have hF : (F.powersetCard j).filter (fun A => A⊆S)=(S∩F).powersetCard j := by
      ext A
      simp only [mem_filter,mem_powersetCard,subset_inter_iff]
      tauto
    rw [← sum_filter,hF,sum_const,nsmul_eq_mul,mul_one,card_powersetCard]
  simp_rw [he,sliceMean_sum]
  let q : ℝ := (k:ℝ)/U.card
  have hq : 0≤q := by dsimp [q]; positivity
  have hL : ∑ A∈F.powersetCard j, sliceMean U k
      (fun S => if A⊆S then (1:ℝ) else 0) ≤ ∑ _A∈F.powersetCard j,q^j := by
    apply sum_le_sum
    intro A hA
    have hh := all_positive_slice_le A U k ((mem_powersetCard.mp hA).1.trans hFU) hk
    simpa only [q,(mem_powersetCard.mp hA).2] using hh
  rw [sum_const,card_powersetCard,nsmul_eq_mul] at hL
  apply hL.trans
  exact (mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div (α := ℝ) j F.card)
    (pow_nonneg hq _)).trans_eq (by rw [mul_pow]; ring)

#print axioms all_positive_slice_le
#print axioms true_hypergeom_factorial_cap
end
end JSP960.CriticalQuery.FixedSample
