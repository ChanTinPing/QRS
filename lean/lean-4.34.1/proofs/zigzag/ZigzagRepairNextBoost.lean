module

public import ZigzagRepairNextElementary
@[expose] public section

/-! A tilted count for a single uniformly chosen label. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Distance

variable {S : Block n} {q : ℝ}

def boost (S : Block n) (q : ℝ) (i : Fin n) := if i ∈ S then q else 1

theorem boost_sum (hq : 1 ≤ q) (small : q * S.card ≤ n) (room : 2*q*k ≤ n) :
    ∑ i, boost S q i ≤ 2*((n+1-k:ℕ):ℝ) := by
  have e (i : Fin n) : boost S q i = 1 + (if i ∈ S then q-1 else 0) := by
    unfold boost
    split <;> ring
  simp only [e,sum_add_distrib,←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
    nsmul_eq_mul,card_univ,Fintype.card_fin,mul_one]
  have q₀ : 0 < q := zero_lt_one.trans_le hq
  have k₀ : (k:ℝ) ≤ n := by
    linarith only [room,mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α:=ℝ) k),
      Nat.cast_nonneg (α:=ℝ) k]
  have kn : k ≤ n := by exact_mod_cast k₀
  rw [Nat.cast_sub (by omega : k ≤ n+1),Nat.cast_add,Nat.cast_one]
  apply (mul_le_mul_iff_right₀ q₀).mp
  linarith only [mul_le_mul_of_nonneg_left small (sub_nonneg.mpr hq),room,q₀]

theorem boost_label (hq : 1 ≤ q) (small : q * S.card ≤ n) (room : 2*q*k ≤ n) :
    ∑ A ∈ (univ : Block n).powersetCard k, q^(S ∩ A).card ≤
      (2:ℝ)^k * (n.choose k:ℝ) := by
  have hq' : 0 ≤ q := zero_le_one.trans hq
  have pos (i : Fin n) : 0 ≤ boost S q i := by unfold boost; split <;> positivity
  have e : (∑ A ∈ (univ : Block n).powersetCard k, q^(S ∩ A).card) =
      elem univ (boost S q) k := by
    refine sum_congr rfl fun A _ => ?_
    unfold boost
    rw [←prod_filter,filter_mem_eq_inter,prod_const,inter_comm]
  rw [e]
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr k.factorial_pos : 0 < (k.factorial:ℝ))).mp
  refine (elem_bound _ _ _ pos).trans
    ((pow_le_pow_left₀ (sum_nonneg fun i _ => pos i) (boost_sum hq small room) k).trans ?_)
  rw [mul_pow,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact_mod_cast (n.pow_sub_le_descFactorial k).trans_eq (Nat.descFactorial_eq_factorial_mul_choose n k)

def catalogue (n b : ℕ) := (univ : Block n).powersetCard b ∪ (univ : Block n).powersetCard (b+1)
def price (A : Block n) : ℝ := 1/(2:ℝ)^(A.card.choose 2)
def weight (n b : ℕ) := expected n b + expected n (b+1)

theorem price_pos (A : Block n) : 0 < price A := by unfold price; positivity

theorem union_le {α : Type} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ A ∈ s ∩ t, 0 ≤ f A) : ∑ A ∈ s ∪ t, f A ≤ ∑ A ∈ s, f A + ∑ A ∈ t, f A :=
  (le_add_of_nonneg_right (sum_nonneg hf)).trans_eq sum_union_inter

theorem price_sum (n b : ℕ) : ∑ A ∈ catalogue n b, price A ≤ weight n b := by
  have e (k : ℕ) : ∑ A ∈ (univ : Block n).powersetCard k, price A = expected n k := by
    have f (A : Block n) (h : A ∈ (univ : Block n).powersetCard k) :
        price A = 1/(2:ℝ)^(k.choose 2) := by rw [price,(mem_powersetCard.mp h).2]
    rw [sum_congr rfl f,sum_const,nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin,
      expected,mul_one_div]
  unfold weight catalogue
  rw [←e,←e]
  exact union_le (fun _ _ => (price_pos _).le)

theorem boost_catalogue (hq : 1 ≤ q) (small : q * S.card ≤ n) (room : 2*q*(↑(b+1):ℝ) ≤ n) :
    ∑ A ∈ catalogue n b, price A * q^(S ∩ A).card ≤ (2:ℝ)^(b+1)*weight n b := by
  have qn : 0 ≤ q := zero_le_one.trans hq
  have one (k : ℕ) (hk : k ≤ b+1) :
      ∑ A ∈ (univ : Block n).powersetCard k, price A * q^(S ∩ A).card ≤
        (2:ℝ)^(b+1)*expected n k := by
    have r := (mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hk)
      (show 0 ≤ 2*q by positivity)).trans room
    have f (A : Block n) (h : A ∈ (univ : Block n).powersetCard k) :
        price A * q^(S ∩ A).card = (1/(2:ℝ)^(k.choose 2))*q^(S ∩ A).card := by
      rw [price,(mem_powersetCard.mp h).2]
    rw [sum_congr rfl f,←mul_sum]
    refine (mul_le_mul_of_nonneg_left (boost_label hq small r) (by positivity)).trans ?_
    rw [expected,mul_left_comm,mul_comm (1/(2:ℝ)^(k.choose 2)),mul_one_div]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
  rw [weight,mul_add]
  refine le_trans (union_le (fun A _ => mul_nonneg (price_pos A).le
    (pow_nonneg qn _))) (add_le_add (one b (Nat.le_succ b)) (one _ le_rfl))

#print axioms boost_catalogue
end Distance

end Response.Zigzag.Replica.FibreRepair
