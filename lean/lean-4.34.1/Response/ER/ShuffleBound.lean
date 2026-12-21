module

public import Response.ER.Empirical
@[expose] public section
open Finset Real Equiv Response.Regular
noncomputable section
namespace Response.ER.Profile
open Probe
variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq A] [DecidableEq I]

def shuffled (w : I → A) (L : (I → A) → ℝ) :=
  (∑ σ : Perm I, L (w ∘ σ)) / Fintype.card (Perm I)

theorem condition (p : Probe.Law A) (w : I → A) (ht : Typical I p (histogram w))
    (L : (I → A) → ℝ) (hL : ∀ v, 0 ≤ L v) :
    shuffled w L ≤ ((Fintype.card I:ℝ)+1)^Fintype.card A * avg (iid p I) L := by
  have he := orbit_identity (iid p I).w L w (by
    intro v σ
    exact Equiv.prod_comp σ (fun i => p.w (v i)))
  have hm : mass I p (histogram w) = weightedCount (iid p I).w (histogram w) := by
    simp [mass,avg,weightedCount,mul_ite]
  rw [← hm] at he
  have he' : mass I p (histogram w) * shuffled w L ≤ avg (iid p I) L := by
    rw [shuffled,← mul_div_assoc,he,mul_div_cancel_left₀ _ (by positivity)]
    apply sum_le_sum
    intro v _
    split
    · exact le_rfl
    exact mul_nonneg ((iid p I).nonneg _) (hL _)
  have h0 : 0 ≤ shuffled w L :=
    div_nonneg (sum_nonneg fun _ _ => hL _) (by positivity)
  apply (le_mul_of_one_le_left h0 (mode p _ ht)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left he' (by positivity)

def splitPair (I A : Type) : (I × Bool → A) ≃ (I → A × A) where
  toFun w i := (w (i,false),w (i,true))
  invFun a i := if i.2 then (a i.1).2 else (a i.1).1
  left_inv w := by funext ⟨i,b⟩; cases b <;> rfl
  right_inv a := by funext i; rfl

omit [DecidableEq A] in
theorem pair_avg (p : Probe.Law A) (K : A → A → ℝ) :
    avg (iid p (I × Bool)) (edgeWeight K) =
      (∑ a, ∑ b, p.w a * p.w b * K a b) ^ Fintype.card I := by
  let f (u : A × A) := p.w u.1 * p.w u.2 * K u.1 u.2
  have he : (∑ a, ∑ b, p.w a * p.w b * K a b) = ∑ a, f a :=
    (Fintype.sum_prod_type f).symm
  rw [he,← card_univ, ← prod_const, Fintype.prod_sum (fun _ : I => f),
    ← Equiv.sum_comp (splitPair I A)]
  apply sum_congr rfl
  intro w _
  change (∏ i, p.w (w i)) * (∏ i, K (w (i,false)) (w (i,true))) = _
  rw [Fintype.prod_prod_type,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simp [f,splitPair,mul_comm]
def penalise (K : A → A → ℝ) (u : A → ℝ) (a b : A) :=
  K a b * exp (-(u a + u b)/2)

omit [DecidableEq A] in
theorem two_ends (p : Probe.Law A) (K : A → A → ℝ) (u : A → ℝ)
    (hK : ∀ a b, 0 ≤ K a b) (hs : ∀ a b, K a b = K b a)
    (hr : ∀ a, ∑ b, p.w b * K a b ≤ exp (u a)) :
    (∑ a, ∑ b, p.w a * p.w b * penalise K u a b) ≤ 1 := by
  let f (a b : A) := p.w a * exp (-u a) * (p.w b * K a b)
  have hf : ∑ a, ∑ b, f a b ≤ 1 := by
    apply le_trans _ p.total.le
    apply sum_le_sum
    intro a _
    unfold f
    rw [← mul_sum]
    apply (mul_le_mul_of_nonneg_left (hr a)
      (mul_nonneg (p.nonneg a) (exp_pos _).le)).trans
    rw [mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one]
  apply le_trans (b := ∑ a, ∑ b, (f a b + f b a)/2)
  · apply sum_le_sum
    intro a _
    apply sum_le_sum
    intro b _
    have he : exp (-(u a+u b)/2) ≤ (exp (-u a) + exp (-u b))/2 := by
      have hx (x : ℝ) : exp (x/2)^2 = exp x := by
        rw [sq,← exp_add,add_halves]
      rw [show -(u a+u b)/2 = -u a/2 + -u b/2 by ring,exp_add]
      nlinarith [sq_nonneg (exp (-u a/2)-exp (-u b/2)),hx (-u a),hx (-u b)]
    unfold penalise f
    rw [hs b a,← mul_assoc]
    apply (mul_le_mul_of_nonneg_left he
      (mul_nonneg (mul_nonneg (p.nonneg a) (p.nonneg b)) (hK a b))).trans
    exact le_of_eq (by ring)
  simp only [← sum_div,sum_add_distrib]
  rw [sum_comm (f := fun a b => f b a)]
  linarith

end Response.ER.Profile
