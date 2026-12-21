module

public import ZigzagRepairNextGroups
@[expose] public section

/-! A witness in the middle range pays an exponentially small
fraction of the unconstrained independent-set expectation. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness

def Middle (P : Finset (Block n)) (b m : ℕ) (U : Block n) : Prop :=
  (∀ D ∈ P, 5*(D ∩ U).card ≤ 4*b) ∧ ∃ D ∈ P, m ≤ (D ∩ U).card

theorem middle_charge {P : Finset (Block n)} {U : Block n} {m : ℕ} {D : ℝ}
    (hD : 1 ≤ D) (hm : 2 ≤ m) (h : Middle P b m U) :
    D^m * (2:ℝ)^groupContacts P U ≤ ∏ A ∈ P, charged b D (A ∩ U).card := by
  let e (A : Block n) := if (A ∩ U).card < 2 then 0 else (A ∩ U).card
  have eq (A : Block n) (hA : A ∈ P) :
      charged b D (A ∩ U).card = D^(e A) * 2^((A ∩ U).card.choose 2) := by
    by_cases small : (A ∩ U).card < 2
    · simp only [charged,e,ite_eq_left small,Nat.choose_eq_zero_of_lt small,pow_zero,mul_one]
    simp only [charged,e,ite_eq_right small,ite_eq_left (h.1 A hA)]
  rw [prod_congr rfl eq,prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply pow_le_pow_right₀ hD
  obtain ⟨A,hA,large⟩ := h.2
  have hv : m ≤ e A := by unfold e; rw [ite_eq_right (not_lt_of_ge (hm.trans large))]; exact large
  exact hv.trans (single_le_sum (f:=e) (fun _ _ => Nat.zero_le _) hA)

def middleSets (P : Finset (Block n)) (u b m : ℕ) :=
  (univ.powersetCard u).filter (Middle P b m)

theorem middle_count {P : Finset (Block n)} {u m : ℕ} {D : ℝ}
    (hd : (2:ℝ)^10 ≤ D) (hn : (n:ℝ) = D^40)
    (dyad : (2:ℝ)^b ≤ D^82) (bs : (b:ℝ)^2 ≤ D)
    (room : (n:ℝ)/2 ≤ ((n-u:ℕ):ℝ)) (hu : u ≤ b) (hb : b < n)
    (hm : 2 ≤ m) (hlo : 4*b < 5*u)
    (size : P.card ≤ n) (cap : ∀ A ∈ P, A.card ≤ b)
    (dis : (P : Set (Block n)).PairwiseDisjoint id) :
    (∑ U ∈ middleSets P u b m, (2:ℝ)^groupContacts P U) ≤
      (n.choose u:ℝ) * exp 1 / D^m := by
  have hD : 1 ≤ D := (by norm_num : (1:ℝ) ≤ 2^10).trans hd
  have dp : 0 < D := zero_lt_one.trans_le hD
  have chart : middleSets P u b m ⊆ (univ : Block n).powersetCard u := filter_subset _ _
  have vn : (univ : Block n).card = n := by simp
  have proper (U : Block n) (hs : U ∈ middleSets P u b m) (A : Block n) (ha : A ∈ P) :
      (A ∩ U).card < u := by
    have hx := (mem_filter.mp hs).2.1 A ha
    omega
  have main := singleGroup_exponential univ P (middleSets P u b m) (by rw [vn]; omega)
    chart dis proper (charged b D) (charged_nn b hD)
    (fun j hj => by simp [charged,hj])
  rw [vn] at main
  have cpos : (0:ℝ) < n.choose u := by exact_mod_cast Nat.choose_pos (hu.trans hb.le)
  rw [le_div_iff₀' (by positivity),mul_sum]
  refine (sum_le_sum (fun U hU => middle_charge hD hm (mem_filter.mp hU).2)).trans ?_
  rw [mul_comm]
  exact (div_le_iff₀ cpos).mp (main.trans (exp_le_exp.mpr
    (group_bound hd hn dyad bs room hu size cap)))

end Witness

end Response.Zigzag.Replica.FibreRepair
