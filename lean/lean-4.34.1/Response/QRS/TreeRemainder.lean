module

public import Response.QRS.TreeStep
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
@[expose] public section

/-! Finite-arity quantitative remainder from genuine replica disagreements. -/

namespace Response.QRS.TreeStep
open Finset

section Replica
variable {K A : Type*} [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A]

/-- Diagonal copy with the marginal at position r. -/
def diag (r : K) (x : K → A) : K → A := fun _ => x r

noncomputable def diagonal (r : K) (w : (K → A) → ℝ) (x : K → A) : ℝ :=
  ∑ y, if diag r y = x then w y else 0

noncomputable def away (r : K) (w : (K → A) → ℝ) (x : K → A) : ℝ :=
  if diag r x = x then 0 else w x

theorem diagonal_mass (r : K) (w : (K → A) → ℝ) :
    ∑ x, diagonal r w x = ∑ x, w x := by
  unfold diagonal
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,ite_true]

theorem defect_eq_away (r : K) (w : (K → A) → ℝ) (x : K → A) :
    w x - diagonal r w x = away r w x - diagonal r (away r w) x := by
  have h : (∑ y, if diag r y = x then w y - away r w y else 0) = w x - away r w x := by
    have e (y : K → A) :
        (if diag r y = x then w y - away r w y else 0) =
          if y = x then w y - away r w y else 0 := by
      by_cases hy : diag r y = y
      · rw [hy]
      · simp only [away,ite_eq_right hy,sub_self,ite_self]
    simp only [e,sum_ite_eq',mem_univ,ite_true]
  have e (y : K → A) :
      (if diag r y = x then w y - away r w y else 0) =
        (if diag r y = x then w y else 0) - (if diag r y = x then away r w y else 0) := by
    split <;> simp
  simp only [e, sum_sub_distrib] at h
  unfold diagonal
  linarith only [h]

omit [DecidableEq K] [Fintype A] in
theorem away_nonneg (r : K) (w : (K → A) → ℝ) (hw : ∀ x, 0 ≤ w x) (x : K → A) :
    0 ≤ away r w x := by
  unfold away
  split
  · exact le_rfl
  · exact hw x

/-- All diagonal defects are paid for by the off-diagonal words. -/
theorem defect_norm (r : K) (w : (K → A) → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∑ x, |w x - diagonal r w x| ≤ 2 * ∑ x, away r w x := by
  have h : ∀ x, 0 ≤ diagonal r (away r w) x := by
    intro x
    apply sum_nonneg
    intro y _
    split
    · exact away_nonneg _ _ hw _
    · exact le_rfl
  calc
    _ ≤ ∑ x, (away r w x + diagonal r (away r w) x) := by
      apply sum_le_sum
      intro x _
      rw [defect_eq_away]
      have e := abs_sub_le (away r w x) (0 : ℝ) (diagonal r (away r w) x)
      rwa [sub_zero,zero_sub,abs_neg,abs_of_nonneg (away_nonneg _ _ hw _),abs_of_nonneg (h x)] at e
    _ = _ := by rw [sum_add_distrib,diagonal_mass,two_mul]

/-- The exact two-position marginal disagreement read directly from a law
on complete replica words. -/
noncomputable def pairMass (r t : K) (w : (K → A) → ℝ) : ℝ :=
  ∑ x, if x t ≠ x r then w x else 0

theorem away_le_pairs (r : K) (w : (K → A) → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∑ x, away r w x ≤ ∑ t, pairMass r t w := by
  unfold pairMass
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  by_cases h : diag r x = x
  · rw [away,ite_eq_left h]
    exact sum_nonneg (fun t _ => by
      split
      · exact hw x
      · exact le_rfl)
  · rw [away,ite_eq_right h]
    obtain ⟨t,ht⟩ : ∃ t, x t ≠ x r := by
      by_contra! he
      exact h (funext fun t => (he t).symm)
    have hn : ∀ s : K, 0 ≤ (if x s ≠ x r then w x else 0) := by
      intro s
      split
      · exact hw x
      · exact le_rfl
    calc
      _ = (if x t ≠ x r then w x else 0) := (ite_eq_left ht).symm
      _ ≤ _ := single_le_sum (fun s _ => hn s) (mem_univ t)

end Replica

section Response
variable {ι : Type*} {E : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (E i)]

theorem term_norm (B : (∀ i, E i) → ℝ) (hB : ∀ x, |B x| ≤ 1)
    (v d : ∀ i, E i → ℝ) (S : Finset ι) :
    |term B v d S| ≤ (∏ i ∈ S, ∑ x, |d i x|) * ∏ i ∈ univ \ S, ∑ x, |v i x| := by
  have e (f g : ι → ℝ) :
      (∏ i ∈ S, f i) * (∏ i ∈ univ \ S, g i) = ∏ i, if i ∈ S then f i else g i := by
    rw [← prod_sdiff (f := fun i => if i ∈ S then f i else g i) (subset_univ S)]
    rw [mul_comm]
    congr 1
    · exact prod_congr rfl fun i hi => (ite_eq_right (mem_sdiff.mp hi).2).symm
    · exact prod_congr rfl fun i hi => (ite_eq_left hi).symm
  unfold term
  calc
    _ ≤ ∑ x, |B x * (∏ i ∈ S, d i (x i)) * ∏ i ∈ univ \ S, v i (x i)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : ∀ i, E i, ∏ i, (if i ∈ S then |d i (x i)| else |v i (x i)|) := by
      apply sum_le_sum
      intro x _
      rw [←e]
      simp only [abs_mul,abs_prod]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (prod_nonneg (fun _ _ => abs_nonneg _)) (hB x))
        (prod_nonneg (fun _ _ => abs_nonneg _))
    _ = _ := by
      rw [e, ← Fintype.prod_sum (f := fun i x => if i ∈ S then |d i x| else |v i x|)]
      apply prod_congr rfl
      intro i _
      by_cases hi : i ∈ S <;> simp [hi]

/-- Retain the zero, one and two open slots. The error uses the same
absolute bound for every gate readout, including a specified output word. -/
theorem remainder_le (B : (∀ i, E i) → ℝ) (hB : ∀ x, |B x| ≤ 1)
    (v d : ∀ i, E i → ℝ) {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (hv : ∀ i, ∑ x, |v i x| ≤ 1) (hd : ∀ i, ∑ x, |d i x| ≤ q) :
    |push B (fun i x => d i x + v i x) -
      ∑ S ∈ univ.powerset.filter (fun S => S.card ≤ 2), term B v d S|
        ≤ (2 : ℝ) ^ Fintype.card ι * q^3 := by
  have h (S : Finset ι) (hS : ¬ S.card ≤ 2) : |term B v d S| ≤ q^3 := by
    have h1 : (∏ i ∈ S, ∑ x, |d i x|) ≤ q^S.card := by
      rw [←prod_const]
      exact prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (fun _ _ => hd _)
    have h2 : (∏ i ∈ univ \ S, ∑ x, |v i x|) ≤ 1 := by
      rw [←prod_const_one (s := univ \ S)]
      exact prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (fun _ _ => hv _)
    have h3 : q^S.card ≤ q^3 := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.lt_of_not_ge hS)
      rw [hj,pow_add]
      exact mul_le_of_le_one_right (pow_nonneg q0 _) (pow_le_one₀ q0 q1)
    exact (term_norm B hB v d S).trans
      ((mul_le_mul h1 h2 (prod_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
        (pow_nonneg q0 _)).trans (by simpa only [mul_one] using h3))
  let T := univ.powerset.filter (fun S : Finset ι => ¬ S.card ≤ 2)
  rw [expand, ← sum_filter_add_sum_filter_not _ (fun S : Finset ι => S.card ≤ 2),
     add_sub_cancel_left]
  calc
    _ ≤ ∑ S ∈ T, |term B v d S| := abs_sum_le_sum_abs _ _
    _ ≤ (T.card : ℝ) * q^3 := by
      rw [←nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ (fun S hS => h S (mem_filter.mp hS).2)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg q0 _)
      rw [←Nat.cast_ofNat (R := ℝ) (n := 2), ←Nat.cast_pow, ←card_univ, ←card_powerset]
      exact_mod_cast card_filter_le _ _

end Response

section Actual
variable {ι K : Type*} {E : ι → Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] [Fintype K] [DecidableEq K]

/-- A bound in terms of genuine two-position disagreement masses.
The parent readout can be an actual deterministic word indicator. -/
theorem replica_remainder_le (B : (∀ i, K → E i) → ℝ) (hB : ∀ x, |B x| ≤ 1)
    (r : K) (w : ∀ i, (K → E i) → ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (hst : ∀ i, ∑ x, w i x = 1)
    {ε : ℝ} (h0 : 0 ≤ ε) (h1 : 2*ε ≤ 1)
    (hp : ∀ i, ∑ t, pairMass r t (w i) ≤ ε) :
    |push B w -
      ∑ S ∈ univ.powerset.filter (fun S => S.card ≤ 2),
        term B (fun i => diagonal r (w i)) (fun i x => w i x - diagonal r (w i) x) S|
        ≤ (2 : ℝ) ^ Fintype.card ι * (2*ε)^3 := by
  have hv i : ∑ x, |diagonal r (w i) x| ≤ 1 := by
    have hh (x : K → E i) : 0 ≤ diagonal r (w i) x := by
      apply sum_nonneg
      intro y _
      split
      · exact hw i y
      · exact le_rfl
    simp only [abs_of_nonneg (hh _), diagonal_mass, hst, le_refl]
  have hd i : ∑ x, |w i x - diagonal r (w i) x| ≤ 2*ε :=
    (defect_norm r (w i) (hw i)).trans
      (mul_le_mul_of_nonneg_left ((away_le_pairs r (w i) (hw i)).trans (hp i)) (by norm_num))
  simpa only [sub_add_cancel] using remainder_le B hB _ _ (mul_nonneg (by norm_num) h0) h1 hv hd


/-- Apply the cubic bound to the actual one-generation probability,
averaging over independent child records. The derived u_i are
the averaged *joint* child completion laws, not independent copies
of their one-answer marginal. -/
theorem one_generation_remainder {Y : Type*} [DecidableEq Y]
    {R : ι → Type*} [∀ i, Fintype (R i)] (F : (∀ i, E i) → Y) (y : K → Y)
    (w : ∀ i, R i → ℝ) (p : ∀ i, R i → (K → E i) → ℝ)
    (r : K) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : 2*ε ≤ 1)
    (hpos : ∀ i x, 0 ≤ ∑ s, w i s * p i s x)
    (htotal : ∀ i, ∑ x, ∑ s, w i s * p i s x = 1)
    (hp : ∀ i, ∑ t, pairMass r t (fun x => ∑ s, w i s * p i s x) ≤ ε) :
    let u (i : ι) (x : K → E i) := ∑ s, w i s * p i s x
    |(∑ s : ∀ i, R i, (∏ i, w i (s i)) * push (wordReadout F y) (fun i => p i (s i))) -
      ∑ S ∈ univ.powerset.filter (fun S => S.card ≤ 2),
        term (wordReadout F y) (fun i => diagonal r (u i))
          (fun i x => u i x - diagonal r (u i) x) S|
        ≤ (2 : ℝ) ^ Fintype.card ι * (2*ε)^3 := by
  dsimp
  rw [average_push]
  refine replica_remainder_le _ (fun x => ?_) r _ hpos htotal h0 h1 hp
  unfold wordReadout
  split <;> norm_num

end Actual

end Response.QRS.TreeStep
