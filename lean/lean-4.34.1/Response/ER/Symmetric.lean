module

public import Response.ER.ShuffleBound
@[expose] public section
open Finset Real Equiv Response.Regular
noncomputable section
namespace Response.ER.Profile
open Probe
variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq A] [DecidableEq I]

omit [DecidableEq I] in
theorem empirical_sum (p : Probe.Law A) (w : I → A) (ht : Typical I p (histogram w))
    (u : A → ℝ) : ∑ i, u (w i) = (Fintype.card I:ℝ) * avg p u := by
  unfold Typical at ht
  simp only [avg,mul_sum,← mul_assoc,← ht]
  simp only [hist_sum,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_mul,ite_mul,
      one_mul,zero_mul]
  rw [sum_comm (f := fun a i => if w i = a then u a else 0)]
  simp

omit [DecidableEq I] in
theorem weight_eq (p : Probe.Law A) (w : I × Bool → A) (ht : Typical (I × Bool) p (histogram w))
    (K : A → A → ℝ) (u : A → ℝ) :
    edgeWeight (penalise K u) w =
      edgeWeight K w * exp (-(Fintype.card I:ℝ) * avg p u) := by
  have he := empirical_sum p w ht u
  rw [Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_bool] at he
  simp only [Fintype.sum_bool,Nat.cast_mul,Nat.cast_ofNat,sum_add_distrib] at he
  simp only [edgeWeight,penalise,prod_mul_distrib,← Real.exp_sum,← sum_div,
    sum_neg_distrib,sum_add_distrib]
  congr 2
  linarith

theorem symmetric_bound (p : Probe.Law A) (w : I × Bool → A)
    (ht : Typical (I × Bool) p (histogram w))
    (K : A → A → ℝ) (u : A → ℝ)
    (hK : ∀ a b, 0 ≤ K a b) (hs : ∀ a b, K a b = K b a)
    (hr : ∀ a, ∑ b, p.w b * K a b ≤ exp (u a)) :
    shuffled w (edgeWeight K) ≤
      ((Fintype.card (I × Bool):ℝ)+1)^Fintype.card A *
        exp (Fintype.card I * avg p u) := by
  have hp (a b : A) : 0 ≤ penalise K u a b :=
    mul_nonneg (hK _ _) (exp_pos _).le
  have hm := condition p w ht (edgeWeight (penalise K u))
    (fun _ => prod_nonneg fun _ _ => hp _ _)
  rw [pair_avg] at hm
  have hc := pow_le_one₀ (sum_nonneg fun a _ => sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (p.nonneg a) (p.nonneg b)) (hp a b))
    (two_ends p K u hK hs hr) (n := Fintype.card I)
  replace hm := hm.trans (mul_le_of_le_one_right (by positivity) hc)
  have he (σ : Perm (I × Bool)) := weight_eq p (w ∘ σ) (by rwa [histogram_comp]) K u
  rw [← div_inv_eq_mul,le_div_iff₀ (by positivity),← exp_neg,← neg_mul]
  simp only [shuffled,he,← sum_mul] at hm ⊢
  rw [div_mul_eq_mul_div]
  exact hm
def mistakes (B : A → A → ℝ) (w : I × Bool → A) :=
  ∑ i, B (w (i,false)) (w (i,true))

def budget (B : A → A → ℝ) (r : ℝ) (w : I × Bool → A) :=
  if mistakes B w ≤ r then (1:ℝ) else 0

theorem budget_bound (p : Probe.Law A) (w : I × Bool → A)
    (ht : Typical (I × Bool) p (histogram w))
    (B : A → A → ℝ) (u : A → ℝ) (r : ℝ) {t : ℝ} (ht' : 0 ≤ t)
    (hs : ∀ a b, B a b = B b a)
    (hr : ∀ a, ∑ b, p.w b * exp (-t * B a b) ≤ exp (u a)) :
    shuffled w (budget B r) ≤
      ((Fintype.card (I × Bool):ℝ)+1)^Fintype.card A *
        exp (Fintype.card I * avg p u + t*r) := by
  let K (a b : A) := exp (-t * B a b)
  have hK := symmetric_bound p w ht K u (fun _ _ => (exp_pos _).le)
    (by intro a b; unfold K; rw [hs]) hr
  rw [exp_add,← mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right hK (exp_pos _).le)
  rw [shuffled,shuffled,div_mul_eq_mul_div,sum_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro σ _
  simp only [edgeWeight,K,← exp_sum,← mul_sum,← exp_add]
  unfold budget
  split
  · rename_i hb
    unfold mistakes at hb
    exact one_le_exp (by rw [neg_mul]; nlinarith)
  exact (exp_pos _).le
end Response.ER.Profile


#print axioms Response.ER.Profile.symmetric_bound
