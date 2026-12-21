module

public import ZigzagRepairNextMiddle
@[expose] public section

/-! First-moment cost of excluding middle intersections, under the
actual single-term density on the ambient graph. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness

variable {P : Finset (Block n)} {u m : ℕ} {D θ β : ℝ}

theorem binomial_back (hu : u ≤ b) (hb : 2*b ≤ n) :
    expected n u ≤ expected n b * ((2:ℝ)^b)^(b-u) := by
  have steps : ∀ k : ℕ, u ≤ k → k ≤ b →
      n.choose u ≤ n.choose k ∧ k.choose 2 ≤ u.choose 2 + b*(k-u) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      intro h
      obtain ⟨h₁,h₂⟩ := ih (by omega)
      refine ⟨h₁.trans (Nat.choose_le_succ_of_lt_half_left (by omega)),?_⟩
      rw [Nat.choose_succ_succ',Nat.choose_one_right,show k+1-u = k-u+1 by omega,mul_add,mul_one]
      norm_num
      omega
  obtain ⟨e,f⟩ := steps b hu le_rfl
  unfold expected
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),← pow_mul,mul_assoc,
    ← pow_add,add_comm (b*(b-u))]
  exact mul_le_mul (by exact_mod_cast e) (pow_le_pow_right₀ (by norm_num) f)
    (by positivity) (by positivity)

def countIn (A : Finset (Block n)) (X : Graph n) : ℝ := ∑ U ∈ A, Zigzag.miss (inside U) X

theorem countIn_mean (P A : Finset (Block n)) (V : Block n) (c : ℕ)
    (ht : 0 ≤ θ) (hp : 0 ≤ β)
    (dis : (P : Set (Block n)).PairwiseDisjoint id)
    (card : ∀ U ∈ A, U.card = u) :
    finiteMean (fun X => patchDensity P V c θ β X * countIn A X) ≤
      (∑ U ∈ A, (2:ℝ)^groupContacts P U) / 2^(u.choose 2) := by
  unfold finiteMean countIn
  simp only [mul_sum]
  rw [sum_comm,sum_div,sum_div]
  refine sum_le_sum fun U hu => ?_
  refine (patchDensity_absence P V c ht hp (inside_subset U)).trans_eq ?_
  rw [single_groupContacts P dis]
  have h := card_sdiff_add_card_inter (inside U) (internal P)
  rw [inside_size,card U hu] at h
  rw [← h,pow_add]
  field_simp

theorem middle_mean (V : Block n) (c : ℕ)
    (ht : 0 ≤ θ) (hp : 0 ≤ β)
    (hd : (2:ℝ)^10 ≤ D) (hn : (n:ℝ) = D^40)
    (dyad : (2:ℝ)^b ≤ D^82) (bs : (b:ℝ)^2 ≤ D)
    (room : (n:ℝ)/2 ≤ ((n-u:ℕ):ℝ)) (hu : u ≤ b) (hb : b < n)
    (hm : 2 ≤ m) (hlo : 4*b < 5*u)
    (size : P.card ≤ n) (cap : ∀ A ∈ P, A.card ≤ b)
    (dis : (P : Set (Block n)).PairwiseDisjoint id) :
    finiteMean (fun X => patchDensity P V c θ β X * countIn (middleSets P u b m) X) ≤
      expected n u * exp 1 / D^m := by
  refine (countIn_mean P _ V c ht hp dis (u:=u)
    (fun U h => (mem_powersetCard.mp (mem_filter.mp h).1).2)).trans ?_
  refine (div_le_div_of_nonneg_right
    (middle_count hd hn dyad bs room hu hb hm hlo size cap dis) (by positivity)).trans_eq ?_
  unfold expected
  ring

#print axioms middle_mean
end Witness

end Response.Zigzag.Replica.FibreRepair
