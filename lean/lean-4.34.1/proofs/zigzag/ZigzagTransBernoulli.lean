module

public import ZigzagTransPrescribed
@[expose] public section

/-! A finite Bernoulli lower bound for sparse compatible prescriptions.
Choosing marks at odds p makes every r-mark prescription cost p^r.
The losses require only its first and second factorial moments. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
variable {I : Type} [DecidableEq I] {B A : Finset I} {p : ℝ}

def mass (B : Finset I) (p : ℝ) (U : Finset I) :=
  ∑ A ∈ B.powerset, if U ⊆ A then p^A.card else 0

omit [DecidableEq I] in
theorem mass_total (B : Finset I) (p : ℝ) :
    ∑ A ∈ B.powerset, p^A.card = (1+p)^B.card := by
  simpa only [oddsSum,oddsNormaliser,prod_const,mul_one] using
    oddsNormaliser_sum B (fun _ => p)

theorem mass_bound (hp : 0 ≤ p) (sub : A ⊆ B) :
    mass B p A ≤ (1+p)^B.card * p^A.card := by
  have eq := oddsProbability_monomial B A (fun _ => p) sub (fun _ => hp)
  rw [oddsProbability,oddsNormaliser,prod_const,prod_const] at eq
  have id : oddsSum B (fun _ => p) (fun T => @ite ℝ (A ⊆ T) (Classical.propDecidable _) 1 0) =
      mass B p A := by
    unfold oddsSum mass
    exact sum_congr rfl fun T _ => by
      by_cases h : A ⊆ T <;> simp [h]
  have e : mass B p A/(1+p)^B.card = (p/(1+p))^A.card := by
    rw [← id]
    exact eq
  rw [mul_comm,← div_le_iff₀ (by positivity),e]
  exact pow_le_pow_left₀ (by positivity) (div_le_self hp (by linarith)) _

def allowed (N : I → Finset I) (R : ℕ) (A : Finset I) :=
  A.card ≤ R ∧ ∀ i ∈ A, ∀ j ∈ A, j ∉ N i

def penalty (B : Finset I) (N : I → Finset I) (R : ℕ) (p : ℝ) (A : Finset I) :=
  (∑ i ∈ B, if ({i} : Finset I) ⊆ A then p^A.card else 0)/((R:ℝ)+1) +
    ∑ i ∈ B, ∑ j ∈ N i, if ({i,j} : Finset I) ⊆ A then p^A.card else 0

theorem paid (hp : 0 ≤ p) (N : I → Finset I) (R : ℕ) (sub : A ⊆ B) :
    p^A.card ≤ (if allowed N R A then p^A.card else 0) + penalty B N R p A := by
  unfold penalty
  have p₁ : 0 ≤ (∑ i ∈ B, if ({i} : Finset I) ⊆ A then p^A.card else 0)/((R:ℝ)+1) :=
    div_nonneg (sum_nonneg fun _ _ => by split <;> positivity) (by positivity)
  have p₂ : 0 ≤ ∑ i ∈ B, ∑ j ∈ N i, if ({i,j} : Finset I) ⊆ A then p^A.card else 0 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity
  split
  · exact le_add_of_nonneg_right (add_nonneg p₁ p₂)
  rename_i bad
  rw [zero_add]
  by_cases h : A.card ≤ R
  · refine le_trans ?_ (le_add_of_nonneg_left p₁)
    have hh : ¬∀ i ∈ A, ∀ j ∈ A, j ∉ N i := fun a => bad ⟨h,a⟩
    push Not at hh
    obtain ⟨i,hi,j,hj,h⟩ := hh
    refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => by split <;> positivity) (sub hi))
    refine le_trans ?_ (single_le_sum (fun _ _ => by split <;> positivity) h)
    rw [ite_eq_left (show ({i,j} : Finset I) ⊆ A from insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩)]
  refine le_trans ?_ (le_add_of_nonneg_right p₂)
  rw [← sum_filter,show B.filter (fun i => ({i} : Finset I) ⊆ A) = A by
    ext i; simp only [mem_filter,singleton_subset_iff]; exact ⟨And.right,fun h => ⟨sub h,h⟩⟩,
    sum_const,nsmul_eq_mul,le_div_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show R+1 ≤ A.card by omega)) (by positivity)

theorem penalty_total (hp : 0 ≤ p) (N : I → Finset I) (R : ℕ) {d : ℝ}
    (sn : ∀ i ∈ B, N i ⊆ B) (ir : ∀ i ∈ B, i ∉ N i)
    (deg : ∀ i ∈ B, ((N i).card:ℝ) ≤ d) :
    ∑ A ∈ B.powerset, penalty B N R p A ≤
      (1+p)^B.card*(B.card*p/((R:ℝ)+1)+B.card*d*p^2) := by
  unfold penalty
  rw [sum_add_distrib,← sum_div,sum_comm,mul_add,← mul_div_assoc]
  apply add_le_add
  · apply div_le_div_of_nonneg_right _ (by positivity)
    rw [mul_left_comm,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    have h := mass_bound hp (singleton_subset_iff.mpr hi)
    rw [card_singleton,pow_one] at h
    exact h
  rw [sum_comm,mul_assoc (B.card:ℝ),mul_left_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  rw [sum_comm,mul_left_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (deg i hi) (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro j hj
  have h := mass_bound hp (show ({i,j} : Finset I) ⊆ B from insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr (sn i hi hj)⟩)
  rw [card_pair (show i ≠ j from fun eq => ir i hi (eq.symm ▸ hj))] at h
  exact h

theorem bernoulli_lower (hp : 0 ≤ p) (N : I → Finset I) (R : ℕ) {d : ℝ}
    (sn : ∀ i ∈ B, N i ⊆ B) (ir : ∀ i ∈ B, i ∉ N i)
    (deg : ∀ i ∈ B, ((N i).card:ℝ) ≤ d) :
    (1+p)^B.card*(1-(B.card*p/((R:ℝ)+1)+B.card*d*p^2)) ≤
      ∑ A ∈ B.powerset.filter (allowed N R), p^A.card := by
  have h := sum_le_sum (s := B.powerset) fun _ ha => paid hp N R (mem_powerset.mp ha)
  rw [mass_total,sum_add_distrib,← sum_filter] at h
  linarith only [h,penalty_total hp N R sn ir deg]
#print axioms bernoulli_lower

end Response.Zigzag.Replica.FibreRepair.Transition
end
