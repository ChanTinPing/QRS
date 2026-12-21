module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# The actual quadratic loss of a two-slot cut

Zero-marginal symmetric 2-copy defects are polarizations of pair
differences. Applying that identity in both slots yields the rectangle
square, with no assumption that cuts form a basis or span all costs.
-/

namespace Response.QRS.PairLoss
open Finset
variable {A B : Type*} [Fintype A] [Fintype B]

noncomputable def pair (D : A → A → ℝ) (f g : A → ℝ) : ℝ :=
  ∑ a, ∑ b, D a b * f a * g b

/-- The quadratic polarization identity in one signed zero-marginal slot. -/
theorem pair_polarize (D : A → A → ℝ) (c : ∀ a, ∑ b, D a b = 0)
    (s : ∀ a b, D a b = D b a) (f g : A → ℝ) :
    pair D f g = -(1/2) * ∑ a, ∑ b, D a b * (f a-f b)*(g a-g b) := by
  have row (u : A → ℝ) : (∑ a, ∑ b, D a b * u a) = 0 := by
    simp only [←sum_mul,c,zero_mul,sum_const_zero]
  have col (u : A → ℝ) : (∑ a, ∑ b, D a b * u b) = 0 := by
    rw [sum_comm]
    simp_rw [s _ _, ←sum_mul, c,zero_mul,sum_const_zero]
  have swap : (∑ a, ∑ b, D a b * f b * g a) = pair D f g := by
    rw [sum_comm]
    unfold pair
    exact sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => by rw [s b a]))
  have p (a b : A) : D a b*(f a-f b)*(g a-g b) =
      D a b*(f a*g a) - D a b*f a*g b - D a b*f b*g a + D a b*(f b*g b) := by ring
  simp only [p,sum_add_distrib,sum_sub_distrib,row,col,swap,pair]
  ring

/-- The two-slot term in averaged cut variance: the affine output term
vanishes when both child defects have total mass zero. The remaining
term is minus the square of the cut probability, tested with two copies. -/
noncomputable def cutQuad (D : A → A → ℝ) (E : B → B → ℝ) (F : A → B → ℝ) : ℝ :=
  -(∑ a, ∑ a', D a a' * pair E (F a) (F a'))

/-- The factor 1/4 is for *ordered* physical pairs in both slots. If each
unordered distinct pair is counted once, the four copies cancel it. -/
theorem rectangle_loss (D : A → A → ℝ) (E : B → B → ℝ) (F : A → B → ℝ)
    (hd : ∀ a, ∑ a', D a a' = 0) (hs : ∀ a a', D a a' = D a' a)
    (he : ∀ b, ∑ b', E b b' = 0) (ht : ∀ b b', E b b' = E b' b) :
    cutQuad D E F = -(1/4) * ∑ b, ∑ b', E b b' *
      ∑ a, ∑ a', D a a' * (F a b-F a b'-(F a' b-F a' b'))^2 := by
  unfold cutQuad
  simp_rw [pair_polarize E he ht]
  have h (a a' : A) : D a a' * (-(1/2) * ∑ b, ∑ b',
      E b b' * (F a b-F a b')*(F a' b-F a' b')) =
      -(1/2) * ∑ b, ∑ b', E b b' * (D a a'*(F a b-F a b')*(F a' b-F a' b')) := by
    simp only [mul_sum]
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro b' _
    ring
  simp only [h,←mul_sum]
  have sw :
      (∑ a, ∑ a', ∑ b, ∑ b', E b b' * (D a a'*(F a b-F a b')*(F a' b-F a' b'))) =
      ∑ b, ∑ b', E b b' * pair D (fun a => F a b-F a b') (fun a => F a b-F a b') := by
    simp only [pair,mul_sum]
    have rot (G : A → B → B → ℝ) :
        (∑ a, ∑ b, ∑ b', G a b b') = ∑ b, ∑ b', ∑ a, G a b b' := by
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      exact sum_comm
    simp_rw [rot]
  rw [sw]
  have te (b b' : B) :
      E b b' * pair D (fun a => F a b-F a b') (fun a => F a b-F a b') =
      -(1/2) * (E b b' * ∑ a, ∑ a', D a a' * (F a b-F a b'-(F a' b-F a' b'))^2) := by
    rw [pair_polarize D hd hs]
    simp only [pow_two,mul_assoc]
    ring
  simp only [te,←mul_sum]
  ring


section Actual
variable {R : Type*} [Fintype R] [DecidableEq A]

/-- Expected joint posterior product minus the fully revealed diagonal
law over the same marginal, for two independent draws after each report. -/
noncomputable def defect (w : R → ℝ) (p : R → A → ℝ) (a a' : A) : ℝ :=
  ∑ r, w r * (p r a * p r a' - if a=a' then p r a else 0)

omit [Fintype A] in
theorem defect_symm (w : R → ℝ) (p : R → A → ℝ) (a a' : A) :
    defect w p a a' = defect w p a' a := by
  by_cases h : a=a'
  · rw [h]
  · simp only [defect,ite_eq_right h,ite_eq_right (Ne.symm h),sub_zero,mul_comm]

theorem defect_row (w : R → ℝ) (p : R → A → ℝ)
    (hp : ∀ r, ∑ a, p r a = 1) (a : A) :
    ∑ a', defect w p a a' = 0 := by
  unfold defect
  rw [sum_comm]
  simp only [←mul_sum,sum_sub_distrib,hp,mul_one,sum_ite_eq,mem_univ,ite_true,
    sub_self,mul_zero,sum_const_zero]

omit [Fintype A] in
theorem defect_offdiag (w : R → ℝ) (p : R → A → ℝ) {a a' : A} (h : a ≠ a') :
    defect w p a a' = ∑ r, w r * p r a * p r a' := by
  simp only [defect,ite_eq_right h,sub_zero,mul_assoc]

omit [Fintype A] in
theorem defect_offdiag_nonneg (w : R → ℝ) (p : R → A → ℝ)
    (hw : ∀ r, 0 ≤ w r) (hp : ∀ r a, 0 ≤ p r a) {a a' : A} (h : a ≠ a') :
    0 ≤ defect w p a a' := by
  rw [defect_offdiag _ _ h]
  exact sum_nonneg (fun r _ => mul_nonneg (mul_nonneg (hw r) (hp r a)) (hp r a'))

end Actual

/-- The explicit variance polynomial for two conditional completions of
a 0/1 readout. This algebra also applies to the same polynomial of an
arbitrary real-valued score. -/
theorem cutQuad_eq_signed_prediction (D : A → A → ℝ) (E : B → B → ℝ) (F : A → B → ℝ)
    (he : ∀ b, ∑ b', E b b' = 0) :
    cutQuad D E F = ∑ a, ∑ a', ∑ b, ∑ b',
      D a a' * E b b' * F a b * (1 - F a' b') := by
  symm
  simp only [mul_sub, mul_one, sum_sub_distrib]
  have row : (∑ a, ∑ a', ∑ b, ∑ b', D a a' * E b b' * F a b) = 0 := by
    have e (a a' : A) (b b' : B) : D a a' * E b b' * F a b =
        (D a a' * F a b) * E b b' := by ring
    simp only [e,←mul_sum,he, mul_zero,sum_const_zero]
  rw [row,zero_sub]
  simp only [cutQuad,pair,mul_sum,mul_assoc]

/-- Nonpositive local correction, with exact criterion for strictness.
The two actual child off-diagonal pair weights are nonnegative; their
diagonal entries need not be. Diagonal pairs produce zero rectangles. -/
theorem cutQuad_sign (D : A → A → ℝ) (E : B → B → ℝ) (F : A → B → ℝ)
    (hd : ∀ a, ∑ a', D a a' = 0) (hs : ∀ a a', D a a' = D a' a)
    (he : ∀ b, ∑ b', E b b' = 0) (ht : ∀ b b', E b b' = E b' b)
    (dp : ∀ a a', a ≠ a' → 0 ≤ D a a') (ep : ∀ b b', b ≠ b' → 0 ≤ E b b') :
    cutQuad D E F ≤ 0 ∧
      (cutQuad D E F < 0 ↔ ∃ a a' b b', a ≠ a' ∧ b ≠ b' ∧
        0 < D a a' ∧ 0 < E b b' ∧ F a b-F a b'-(F a' b-F a' b') ≠ 0) := by
  let R (a a' : A) (b b' : B) := F a b-F a b'-(F a' b-F a' b')
  let s (b b' : B) (a a' : A) := E b b' * D a a' * (R a a' b b')^2
  have hnon (b b' : B) (a a' : A) : 0 ≤ s b b' a a' := by
    by_cases ha : a=a'
    · subst a'
      simp only [s,R,sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,le_refl]
    by_cases hb : b=b'
    · subst b'
      simp only [s,R,sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,le_refl]
    exact mul_nonneg (mul_nonneg (ep _ _ hb) (dp _ _ ha)) (sq_nonneg _)
  have hsum : cutQuad D E F = -(1/4) * ∑ b, ∑ b', ∑ a, ∑ a', s b b' a a' := by
    rw [rectangle_loss D E F hd hs he ht]
    simp only [s,R,mul_sum,mul_assoc]
  rw [hsum]
  constructor
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hnon _ _ _ _)
  · have hneg (z : ℝ) : -(1/4)*z < 0 ↔ 0 < z := by
      constructor <;> intro h <;> linarith
    rw [hneg]
    simp only [sum_pos_iff_of_nonneg (fun _ _ => hnon _ _ _ _),
      sum_pos_iff_of_nonneg (fun _ _ => sum_nonneg fun _ _ => hnon _ _ _ _),
      sum_pos_iff_of_nonneg (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hnon _ _ _ _),
      sum_pos_iff_of_nonneg (fun _ _ =>
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hnon _ _ _ _),
      mem_univ,true_and]
    constructor
    · rintro ⟨b,b',a,a',h⟩
      have ha : a ≠ a' := by
        intro e
        subst a'
        simp only [s,R,sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] at h
        exact lt_irrefl _ h
      have hb : b ≠ b' := by
        intro e
        subst b'
        simp only [s,R,sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] at h
        exact lt_irrefl _ h
      have hd0 := dp _ _ ha
      have he0 := ep _ _ hb
      have ht : R a a' b b' ≠ 0 := by
        intro e
        simp only [s,e,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] at h
        exact lt_irrefl _ h
      have hprod : 0 < E b b' * D a a' :=
        (mul_pos_iff_of_pos_right (sq_pos_of_ne_zero ht)).1 h
      have hdp : 0 < D a a' := lt_of_le_of_ne hd0 (fun e => by rw [←e,mul_zero] at hprod; exact lt_irrefl _ hprod)
      have hep : 0 < E b b' := lt_of_le_of_ne he0 (fun e => by rw [←e,zero_mul] at hprod; exact lt_irrefl _ hprod)
      exact ⟨a,a',b,b',ha,hb,hdp,hep,ht⟩
    · rintro ⟨a,a',b,b',_,_,ha,hb,hh⟩
      exact ⟨b,b',a,a',mul_pos (mul_pos hb ha) (sq_pos_of_ne_zero hh)⟩


/-- The true child pair laws suffice to call the local variance formula.
No type-balance or stationary tree hypothesis is needed at this gate. -/
theorem actual_cut_loss [DecidableEq A] [DecidableEq B]
    {R S : Type*} [Fintype R] [Fintype S]
    (w : R → ℝ) (p : R → A → ℝ) (v : S → ℝ) (q : S → B → ℝ)
    (hp : ∀ r, ∑ a, p r a = 1) (hq : ∀ s, ∑ b, q s b = 1)
    (F : A → B → ℝ) :
    (∑ a, ∑ a', ∑ b, ∑ b', defect w p a a' * defect v q b b' *
        F a b * (1-F a' b')) =
      -(1/4) * ∑ b, ∑ b', defect v q b b' *
        ∑ a, ∑ a', defect w p a a' * (F a b-F a b'-(F a' b-F a' b'))^2 := by
  rw [←cutQuad_eq_signed_prediction (defect w p) (defect v q) F (defect_row v q hq)]
  exact rectangle_loss _ _ _ (defect_row w p hp) (defect_symm w p)
    (defect_row v q hq) (defect_symm v q)

theorem actual_cut_nonpos [DecidableEq A] [DecidableEq B]
    {R S : Type*} [Fintype R] [Fintype S]
    (w : R → ℝ) (p : R → A → ℝ) (v : S → ℝ) (q : S → B → ℝ)
    (hp : ∀ r, ∑ a, p r a = 1) (hq : ∀ s, ∑ b, q s b = 1)
    (hw : ∀ r, 0 ≤ w r) (hv : ∀ s, 0 ≤ v s)
    (hp0 : ∀ r a, 0 ≤ p r a) (hq0 : ∀ s b, 0 ≤ q s b)
    (F : A → B → ℝ) :
    (∑ a, ∑ a', ∑ b, ∑ b', defect w p a a' * defect v q b b' *
        F a b * (1-F a' b')) ≤ 0 := by
  rw [←cutQuad_eq_signed_prediction (defect w p) (defect v q) F (defect_row v q hq)]
  exact (cutQuad_sign _ _ _ (defect_row w p hp) (defect_symm w p)
    (defect_row v q hq) (defect_symm v q)
    (fun _ _ => defect_offdiag_nonneg w p hw hp0)
    (fun _ _ => defect_offdiag_nonneg v q hv hq0)).1

end Response.QRS.PairLoss
