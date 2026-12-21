module

public import Response.ER.Empirical
@[expose] public section
open Finset Real Equiv Response.Regular
noncomputable section
namespace Response.ER.Profile
open Probe
variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq A] [DecidableEq I]

def dup (τ : A → A) (w : I → A) (e : I × Bool) :=
  if e.2 then τ (w e.1) else w e.1

def fit (τ : A → A) (w : I × Bool → A) : ℝ :=
  if w = dup τ (fun i => w (i,false)) then 1 else 0

def hits (I : Type) [Fintype I] [DecidableEq I] (τ : A → A) (t : A → ℕ) :=
  ∑ a : I → A, if histogram (dup τ a) = t then (1:ℝ) else 0

def matching (τ : A → A) (w : I × Bool → A) :=
  (∑ σ : Perm (I × Bool), fit τ (w ∘ σ)) / Fintype.card (Perm (I × Bool))

omit [Fintype A] in
theorem matching_nonneg (τ : A → A) (w : I × Bool → A) : 0 ≤ matching τ w :=
  div_nonneg (sum_nonneg fun _ _ => by unfold fit; split <;> norm_num) (by positivity)

theorem hits_eq (τ : A → A) (t : A → ℕ) :
    weightedCount (fit (I := I) τ) t = hits I τ t := by
  let f (w : I × Bool → A) := if histogram w = t then (1:ℝ) else 0
  have he (w : I × Bool → A) : (if histogram w = t then fit τ w else 0) =
      ∑ a : I → A, if a = (fun i => w (i,false)) then
        (if w = dup τ a then f w else 0) else 0 := by
    rw [sum_ite_eq',ite_eq_left (mem_univ _)]
    unfold fit f
    split_ifs <;> rfl
  have hd (a : I → A) (w : I × Bool → A) :
      (if a = (fun i => w (i,false)) then (if w = dup τ a then f w else 0) else 0) =
      if w = dup τ a then f w else 0 := by
    by_cases h : w = dup τ a
    · subst w; simp [dup]
    simp [h]
  simp only [weightedCount,he,hd]
  rw [sum_comm]
  simp only [sum_ite_eq',mem_univ,ite_true]
  rfl

theorem orbit (τ : A → A) (w : I × Bool → A) :
    matching τ w * ways (I × Bool) (histogram w) = hits I τ (histogram w) := by
  have he := orbit_identity (fun _ => 1) (fit τ) w (by intros; rfl)
  simp only [one_mul,hits_eq] at he
  rw [matching,div_mul_eq_mul_div,div_eq_iff (by positivity)]
  rw [mul_comm,mul_comm (hits _ _ _)]
  exact he

omit [Fintype A] [DecidableEq I] in
theorem dup_hist (τ : A → A) (hτ : Function.Involutive τ) (a : I → A) (x : A) :
    histogram (dup τ a) x = histogram a x + histogram a (τ x) := by
  have h (u : A) : τ u = x ↔ u = τ x :=
    ⟨fun he => by rw [← he,hτ u],fun he => by rw [he,hτ x]⟩
  simp only [hist_sum,Fintype.sum_prod_type,Fintype.sum_bool,dup,Bool.false_eq_true,
    ite_false,ite_true,h,sum_add_distrib]
  exact add_comm _ _

variable (p : Probe.Law A) (τ : A → A)

theorem hits_upper (hp : ∀ x, p.w (τ x) = p.w x) {t : A → ℕ}
    (ht : Typical (I × Bool) p t) :
    hits I τ t ≤ exp (Fintype.card I * entropy p) := by
  let c := exp (Fintype.card I * entropy p)
  apply le_trans (b := ∑ a : I → A, c * (iid p I).w a)
  · apply sum_le_sum
    intro a _
    split
    · rename_i he
      have hu : (iid p I).w a ^ 2 = exp (-(Fintype.card (I × Bool):ℝ) * entropy p) := by
        rw [← log_product p (w := dup τ a) (he.symm ▸ ht)]
        simp [iid,Fintype.prod_prod_type,dup,hp,sq,prod_mul_distrib]
      have hsq : (c * (iid p I).w a)^2 = 1 := by
        rw [mul_pow,hu,show c^2 = exp (2*(Fintype.card I*entropy p)) by
          unfold c; rw [two_mul,exp_add,sq],← exp_add,Fintype.card_prod,Fintype.card_bool]
        push_cast
        ring_nf
        simp
      have h0 := mul_nonneg (by unfold c; positivity : 0 ≤ c) ((iid p I).nonneg a)
      nlinarith
    exact mul_nonneg (by unfold c; positivity) ((iid p I).nonneg a)
  rw [← mul_sum,(iid p I).total,mul_one]

theorem hits_lower (hτ : Function.Involutive τ) (hp : ∀ x, p.w (τ x) = p.w x) {t u : A → ℕ}
    (ht : Typical (I × Bool) p t) (hu : Typical I p u) :
    exp (Fintype.card I * entropy p) ≤ ((Fintype.card I:ℝ)+1)^Fintype.card A * hits I τ t := by
  apply (ways_bounds p hu).1.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro a _
  split
  · rename_i h
    have he : histogram (dup τ a) = t := by
      funext x
      rw [dup_hist τ hτ,h]
      have ht' := ht x
      rw [Fintype.card_prod,Fintype.card_bool] at ht'
      have hu' := hu (τ x)
      rw [hp] at hu'
      have h' : (u x:ℝ) + u (τ x) = t x := by
        push_cast at ht'
        linarith [hu x]
      exact_mod_cast h'
    simp [he]
  split <;> norm_num

theorem match_bounds (hτ : Function.Involutive τ) (hp : ∀ x, p.w (τ x) = p.w x)
    (w : I × Bool → A) (ht : Typical (I × Bool) p (histogram w)) :
    matching τ w ≤ (2*Fintype.card I+1:ℝ)^Fintype.card A * exp (-(Fintype.card I:ℝ)*entropy p) ∧
    ∀ u : A → ℕ, Typical I p u →
      exp (-(Fintype.card I:ℝ)*entropy p) ≤
        ((Fintype.card I:ℝ)+1)^Fintype.card A * matching τ w := by
  obtain ⟨hl,hu⟩ := ways_bounds p ht
  let m := (Fintype.card I:ℝ)
  have hI : (Fintype.card (I × Bool):ℝ) = 2*m := by
    rw [Fintype.card_prod,Fintype.card_bool]; unfold m; push_cast; ring
  rw [hI] at hl hu
  have he : exp (-m*entropy p) * exp (2*m*entropy p) = exp (m*entropy p) := by
    rw [← exp_add]; congr 1; ring
  constructor
  · apply le_of_mul_le_mul_right _ (exp_pos (2*m*entropy p))
    rw [mul_assoc _ (exp _) (exp _),he]
    apply (mul_le_mul_of_nonneg_left hl (matching_nonneg τ w)).trans
    rw [mul_left_comm,orbit]
    exact mul_le_mul_of_nonneg_left (hits_upper p τ hp ht) (by unfold m; positivity)
  intro u h
  apply le_of_mul_le_mul_right _ (exp_pos (2*m*entropy p))
  rw [he,mul_assoc _ (matching τ w) (exp _)]
  apply (hits_lower p τ hτ hp ht h).trans
  rw [← orbit τ w]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (matching_nonneg τ w)) (by positivity)
end Response.ER.Profile
