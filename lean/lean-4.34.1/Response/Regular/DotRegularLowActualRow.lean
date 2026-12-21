module

public import Response.Regular.DotRegularLowOverlapMGF
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Field
@[expose] public section

noncomputable section
open Finset Nat
open scoped Classical
namespace Response.Regular.LowDegree

theorem actual_overlap_expand {I : Type*} [DecidableEq I] {A B : Finset I}
    (ha : A.card = 2) (t : ℝ) :
    t^(A ∩ B).card = 1 + (t-1)*((A∩B).card:ℝ) +
      (if A ⊆ B then 1 else 0)*(t-1)^2 := by
  have h := Finset.card_le_card (Finset.inter_subset_left (s₁ := A) (s₂ := B))
  have e : A ⊆ B ↔ (A∩B).card = 2 := by
    constructor
    · intro hsub
      rwa [Finset.inter_eq_left.mpr hsub]
    · intro hcard
      have eq : A∩B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      exact Finset.inter_eq_left.mp eq
  have hh : (A∩B).card = 0 ∨ (A∩B).card = 1 ∨ (A∩B).card = 2 := by omega
  rcases hh with h0 | h1 | h2
  · have h : ¬ A ⊆ B := fun h => by have := e.mp h; omega
    rw [ite_eq_right h,h0]; norm_num
  · have h : ¬ A ⊆ B := fun h => by have := e.mp h; omega
    rw [ite_eq_right h,h1]; norm_num
  · rw [ite_eq_left (e.mpr h2),h2]; norm_num; ring

theorem overlap_count_sum {I : Type*} [DecidableEq I] {A S : Finset I} (hAS : A ⊆ S) :
    (∑ B ∈ S.powersetCard 2, (A∩B).card) = A.card*(S.card-1) := by
  have e (B : Finset I) : (A∩B).card = ∑ a ∈ A, (if a ∈ B then 1 else 0) := by
    rw [← Finset.sum_filter]
    have h : A.filter (fun a => a ∈ B) = A∩B := by ext a; simp
    rw [h]
    simp
  simp_rw [e]
  rw [Finset.sum_comm]
  have f (a : I) (ha : a ∈ A) :
      (∑ B ∈ S.powersetCard 2, (if a ∈ B then 1 else 0)) = S.card-1 := by
    rw [← Finset.sum_filter]
    have iff' (B : Finset I) : a ∈ B ↔ {a} ⊆ B := Finset.singleton_subset_iff.symm
    simp_rw [iff']
    simp only [Finset.sum_const,smul_eq_mul,mul_one]
    rw [Finset.card_filter_powersetCard_subset _ _ _ (Finset.singleton_subset_iff.mpr (hAS ha)) (by simp)]
    simp
  rw [Finset.sum_congr rfl f]
  simp

theorem actual_overlap_pgf {I : Type*} [DecidableEq I] {A S : Finset I}
    (ha : A.card = 2) (hAS : A ⊆ S) (t : ℝ) :
    (∑ B ∈ S.powersetCard 2, t^(A∩B).card) / ((S.card.choose 2):ℝ) ≤
      (1-2/(S.card:ℝ)+(2/(S.card:ℝ))*t)^2 := by
  have hd : 2 ≤ S.card := by simpa [ha] using Finset.card_le_card hAS
  have hD : 2 ≤ (S.card:ℝ) := by exact_mod_cast hd
  have hD1 : 0 < (S.card:ℝ)-1 := by linarith
  have hD0 : 0 < (S.card:ℝ) := by linarith
  have em := overlap_count_sum hAS
  have eS :
      (∑ B ∈ S.powersetCard 2, (if A ⊆ B then (1:ℝ) else 0)) = 1 := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    rw [Finset.card_filter_powersetCard_subset _ _ _ hAS (by omega),ha]
    simp
  simp_rw [actual_overlap_expand ha t]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_powersetCard]
  rw [← Finset.mul_sum,← Finset.sum_mul,eS,one_mul,← Nat.cast_sum,em,ha]
  have ec : (S.card.choose 2 : ℝ) = (S.card:ℝ)*((S.card:ℝ)-1)/2 := by
    have h := Nat.choose_mul_factorial_mul_factorial hd
    rw [show 2! = 2 by decide] at h
    have e : (S.card-2).succ.succ = S.card := by omega
    have fac : S.card.factorial = S.card*(S.card-2).succ*(S.card-2).factorial := by
      conv_lhs => rw [← e,Nat.factorial_succ,Nat.factorial_succ]
      rw [mul_assoc]
      congr 1
    rw [fac] at h
    have k := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (S.card-2)) h
    have e2 : (S.card - 2).succ = S.card - 1 := by omega
    rw [e2] at k
    have kr : ((S.card.choose 2 : ℕ):ℝ)*2 =
        (S.card:ℝ)*((S.card-1:ℕ):ℝ) := by exact_mod_cast k
    rw [Nat.cast_sub (show 1 ≤ S.card by omega),Nat.cast_one] at kr
    linarith
  rw [ec]
  have e : ((S.card:ℝ)*((S.card:ℝ)-1)/2 + (t-1)*((2*(S.card-1):ℕ):ℝ) + (t-1)^2) /
       ((S.card:ℝ)*((S.card:ℝ)-1)/2) =
        1 + 2*(2/(S.card:ℝ))*(t-1) + (2/((S.card:ℝ)*((S.card:ℝ)-1)))*(t-1)^2 := by
    push_cast [Nat.cast_sub (show 1 ≤ S.card by omega)]
    field_simp [hD0.ne',hD1.ne']
  -- The PGF is compared through its polynomial form; the actual counts are above.
  have ep := mul_le_mul_of_nonneg_right (show 2/((S.card:ℝ)*((S.card:ℝ)-1)) ≤ (2/(S.card:ℝ))^2 by
    rw [div_pow]
    apply (div_le_div_iff₀ (mul_pos hD0 hD1) (pow_pos hD0 _)).2
    norm_num
    nlinarith [mul_nonneg hD0.le (sub_nonneg.mpr hD)]) (sq_nonneg (t-1))
  rw [e]
  nlinarith [ep]


abbrev Choice (D : ℕ) := {B : Finset (Fin D) // B ∈ (univ : Finset (Fin D)).powersetCard 2}
abbrev Layout (D n : ℕ) := Fin n → Choice D

def layoutOverlap {D n : ℕ} (a b : Layout D n) : ℕ :=
  ∑ i, ((a i).val ∩ (b i).val).card

theorem choiceCard (D : ℕ) : Fintype.card (Choice D) = D.choose 2 := by
  unfold Choice
  rw [Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]


def layoutWeight (D n : ℕ) : ℝ := ((D.choose 2 : ℝ)^n)⁻¹

theorem layoutCard (D n : ℕ) : Fintype.card (Layout D n) = (D.choose 2)^n := by
  change Fintype.card (Fin n → Choice D) = _
  rw [Fintype.card_fun,choiceCard,Fintype.card_fin]

theorem layoutWeight_sum (D n : ℕ) (hd : 2 ≤ D) :
    (∑ _ : Layout D n, layoutWeight D n) = 1 := by
  have hp : 0 < D.choose 2 := Nat.choose_pos hd
  simp [layoutWeight,show (D.choose 2:ℝ) ≠ 0 by exact_mod_cast hp.ne']

theorem actual_layout_overlap_le {D n : ℕ} (a b : Layout D n) :
    layoutOverlap a b ≤ 2*n := by
  unfold layoutOverlap
  calc
    _ ≤ ∑ _ : Fin n, (2:ℕ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact (Finset.card_le_card Finset.inter_subset_left).trans
        (Finset.mem_powersetCard.mp (a i).property).2.le
    _ = _ := by simp [mul_comm]

theorem actual_layout_overlap_exp {D n : ℕ} (hd : 2 ≤ D) (a : Layout D n) (t : ℝ) :
    (∑ b : Layout D n, layoutWeight D n * Real.exp (t*(layoutOverlap a b : ℝ))) ≤
      Real.exp ((2*n:ℕ)* Real.log (1-2/(D:ℝ)+(2/(D:ℝ))*Real.exp t)) := by
  have hD : (2:ℝ) ≤ D := by exact_mod_cast hd
  have kp : (0:ℝ) < D.choose 2 := by exact_mod_cast Nat.choose_pos hd
  have p : 0 < 2/(D:ℝ) := by positivity
  have p1 : 2/(D:ℝ) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have pos : 0 < 1-2/(D:ℝ)+(2/(D:ℝ))*Real.exp t :=
    add_pos_of_nonneg_of_pos (by linarith) (mul_pos p (Real.exp_pos _))
  let f (i : Fin n) (j : Choice D) := Real.exp (t*((a i).val ∩ j.val).card) / (D.choose 2 : ℝ)
  have gg (i : Fin n) :
      (∑ j : Choice D, f i j) ≤ (1-2/(D:ℝ)+(2/(D:ℝ))*Real.exp t)^2 := by
    unfold f
    rw [← Finset.sum_div]
    simp only [mul_comm t,Real.exp_natCast_mul]
    have e := Finset.sum_subtype ((univ : Finset (Fin D)).powersetCard 2)
      (p := fun j => j ∈ (univ : Finset (Fin D)).powersetCard 2)
      (F := inferInstanceAs (Fintype (Choice D))) (fun _ => Iff.rfl)
      (fun j : Finset (Fin D) => Real.exp t ^ ((a i).val ∩ j).card)
    rw [← e]
    have h := actual_overlap_pgf (S := (univ : Finset (Fin D))) (A := (a i).val)
      (Finset.mem_powersetCard.mp (a i).property).2 (Finset.subset_univ _) (Real.exp t)
    simpa using h
  have e (b : Layout D n) :
      layoutWeight D n * Real.exp (t*(layoutOverlap a b : ℝ)) = ∏ i, f i (b i) := by
    unfold layoutWeight layoutOverlap f
    rw [Nat.cast_sum,Finset.mul_sum,Real.exp_sum,Finset.prod_div_distrib]
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,div_eq_mul_inv,mul_comm]
  simp_rw [e]
  rw [← Fintype.prod_sum]
  calc
    _ ≤ ∏ _ : Fin n, (1-2/(D:ℝ)+(2/(D:ℝ))*Real.exp t)^2 := by
      refine Finset.prod_le_prod₀ ?_ (fun i _ => gg i)
      exact fun i _ => Finset.sum_nonneg (fun j _ => by dsimp [f]; positivity)
    _ = _ := by
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Real.exp_natCast_mul,Real.exp_log pos]
      rw [← pow_mul]

#print axioms actual_layout_overlap_exp
end Response.Regular.LowDegree