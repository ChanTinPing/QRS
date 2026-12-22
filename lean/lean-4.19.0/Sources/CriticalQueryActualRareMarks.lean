module

public import CriticalQueryFixedSampleKL
public import CriticalQueryOrderedTripleWitness
@[expose] public section

/-!
# Genuine hypergeometric Bonferroni for rare FIFO surplus marks
This proves the two standard rare errors with the actual without-
replacement law. A realized path may later use the separate predictable
hazard lemma without any uniform integrability assumption.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset
variable {V : Type*} [DecidableEq V]
noncomputable section

theorem num_positive_pairs_eq (F S : Finset V) :
    (∑ xy ∈ F.offDiag, indicator S xy.1 * indicator S xy.2) =
      ((S ∩ F).offDiag.card : ℝ) := by
  classical
  have hf : F.offDiag.filter (fun xy => xy.1 ∈ S ∧ xy.2 ∈ S) = (S ∩ F).offDiag := by
    ext xy
    simp only [mem_offDiag,mem_filter,mem_inter]
    tauto
  rw [← hf,card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro xy _
  by_cases h1 : xy.1 ∈ S <;> by_cases h2 : xy.2 ∈ S <;> simp [indicator,h1,h2]

/-- Actual conditional second factorial moment, not a product approximation. -/
theorem actual_positive_pair_mean (U F : Finset V) (k : ℕ) (hFU : F ⊆ U) (hk : k+1 ≤ U.card) :
    let q := ((k : ℝ)+1)/U.card
    sliceMean U (k+1) (fun S => (((S ∩ F).card.choose 2 : ℕ) : ℝ)) ≤
       (F.card.choose 2 : ℝ)*q^2 := by
  classical
  let q := ((k : ℝ)+1)/U.card
  have he (S : Finset V) : (((S ∩ F).card.choose 2 : ℕ) : ℝ) =
      (1/2)*(∑ xy ∈ F.offDiag, indicator S xy.1 * indicator S xy.2) := by
    rw [num_positive_pairs_eq,offDiag_card_eq_twice_choose,Nat.cast_mul,Nat.cast_ofNat]
    ring
  simp only [he,sliceMean_smul,sliceMean_sum]
  have h0 : ∑ xy ∈ F.offDiag,
      sliceMean U (k+1) (fun S => indicator S xy.1 * indicator S xy.2) ≤
        ∑ _xy ∈ F.offDiag, q^2 := by
    apply sum_le_sum
    intro xy hxy
    obtain ⟨hx,hy,hneq⟩ := mem_offDiag.mp hxy
    exact two_labels_le_product U k xy.1 xy.2 (hFU hx) (hFU hy) hneq hk
  have h1 := mul_le_mul_of_nonneg_left h0 (show (0:ℝ)≤1/2 by norm_num)
  simp only [sum_const,nsmul_eq_mul,offDiag_card_eq_twice_choose,Nat.cast_mul,Nat.cast_ofNat] at h1
  change _ ≤ (F.card.choose 2 : ℝ)*q^2
  nlinarith

/-- True probability of a nonempty tagged batch differs from the first
moment only by the controlled multiple-child term. -/
theorem actual_mark_probability_bracket (U F : Finset V) (k : ℕ)
    (hFU : F ⊆ U) (hk : k+1 ≤ U.card) :
    let q := ((k : ℝ)+1)/U.card
    let a := sliceMean U (k+1) (fun S => if (S ∩ F).Nonempty then 1 else 0)
    0 ≤ (F.card : ℝ)*q-a ∧
      (F.card : ℝ)*q-a ≤ (F.card.choose 2 : ℝ)*q^2 := by
  classical
  let q := ((k : ℝ)+1)/U.card
  let a := sliceMean U (k+1) (fun S => if (S ∩ F).Nonempty then 1 else 0)
  change 0 ≤ (F.card : ℝ)*q-a ∧ (F.card : ℝ)*q-a ≤ (F.card.choose 2 : ℝ)*q^2
  have he : sliceMean U (k+1) (fun S => ((S ∩ F).card : ℝ)) = F.card*q := by
    simpa only [Nat.cast_add,Nat.cast_one,q] using sliceMean_inter U F (k+1) hFU hk
  have hL : a ≤ (F.card : ℝ)*q := by
    simpa only [Nat.cast_add,Nat.cast_one,q] using conditional_mark_collision_bound U F (k+1) hFU hk
  refine ⟨sub_nonneg.mpr hL,?_⟩
  rw [← he,show a = sliceMean U (k+1) (fun S => if (S∩F).Nonempty then 1 else 0) from rfl,
    ← sliceMean_sub]
  apply le_trans _ (actual_positive_pair_mean U F k hFU hk)
  apply sliceMean_mono
  intro S
  by_cases h : (S∩F).Nonempty
  · rw [ite_eq_left h]
    have hc : 1 ≤ (S∩F).card := one_le_card.mpr h
    have h1 : (S∩F).card-1 ≤ (S∩F).card.choose 2 := by
      generalize (S∩F).card = m at *
      cases m with
      | zero => omega
      | succ t => simp [Nat.choose_succ_succ,Nat.choose_one_right]
    exact_mod_cast (show (S∩F).card-1 ≤ (S∩F).card.choose 2 from h1)
  · simp [not_nonempty_iff_eq_empty.mp h]

/-- Probability of two retained tagged labels, separately from one child
with two old neighbors. For the latter use the H≥2 candidate set. -/
theorem actual_two_marked_children (U F : Finset V) (k : ℕ)
    (hFU : F ⊆ U) (hk : k+1 ≤ U.card) :
    sliceMean U (k+1) (fun S => if 2 ≤ (S∩F).card then 1 else 0) ≤
      (F.card.choose 2 : ℝ)*(((k : ℝ)+1)/U.card)^2 := by
  apply le_trans _ (actual_positive_pair_mean U F k hFU hk)
  apply sliceMean_mono
  intro S
  by_cases h : 2 ≤ (S∩F).card
  · rw [ite_eq_left h]
    exact_mod_cast (Nat.choose_pos h)
  · rw [ite_eq_right h]
    positivity

#print axioms actual_positive_pair_mean
#print axioms actual_mark_probability_bracket
#print axioms actual_two_marked_children
end
end JSP960.CriticalQuery.FixedSample

