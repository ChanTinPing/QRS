module

public import Response.ER.Mode
@[expose] public section
open Finset Real Response.Regular
noncomputable section
namespace Response.ER.Profile
open Probe
variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq A] [DecidableEq I]

def entropy (p : Probe.Law A) := -(∑ a, p.w a * log (p.w a))

def Typical (I : Type) [Fintype I] (p : Probe.Law A) (h : A → ℕ) :=
  ∀ a, (h a:ℝ) = Fintype.card I * p.w a

variable (p : Probe.Law A)
omit [DecidableEq I] in
theorem log_product {w : I → A} (ht : Typical I p (histogram w)) :
    (∏ i, p.w (w i)) = exp (-(Fintype.card I:ℝ) * entropy p) := by
  have h (i : I) : 0 < p.w (w i) := by
    have hh : 0 < histogram w (w i) := Fintype.card_pos_iff.mpr ⟨⟨i,rfl⟩⟩
    have hh' : 0 < (histogram w (w i):ℝ) := by exact_mod_cast hh
    rw [ht] at hh'
    exact pos_of_mul_pos_right hh' (by positivity)
  have he (f : A → ℝ) :
      ∑ a, (histogram w a:ℝ) * f a = ∑ i, f (w i) := by
    simp only [hist_sum,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_mul,ite_mul,
      one_mul,zero_mul]
    rw [sum_comm]
    simp
  rw [← Real.exp_log (prod_pos (fun i _ => h i)),Real.log_prod (fun i _ => (h i).ne')]
  congr 1
  rw [← he (fun a => log (p.w a))]
  unfold Typical at ht
  simp only [ht,entropy,mul_sum,mul_assoc,neg_mul_neg]

theorem mass_pos {t : A → ℕ} (ht : Typical I p t) : 0 < mass I p t :=
  pos_of_mul_pos_right (zero_lt_one.trans_le (mode p t ht)) (by positivity)

theorem mass_le (t : A → ℕ) : mass I p t ≤ 1 := by
  apply le_trans _ (avg_const (iid p I) _).le
  exact Probe.mono _ fun _ => by split <;> norm_num

def ways (I : Type) [Fintype I] [DecidableEq I] (t : A → ℕ) :=
  ∑ w : I → A, if histogram w = t then (1:ℝ) else 0

theorem ways_eq {t : A → ℕ} (ht : Typical I p t) :
    ways I t = exp (Fintype.card I * entropy p) * mass I p t := by
  simp only [ways,mass,avg,mul_sum]
  apply sum_congr rfl
  intro w _
  split
  · rename_i h
    subst t
    change 1 = _ * ((∏ i, p.w (w i)) * 1)
    rw [log_product p ht,mul_one,← exp_add]
    simp
  · simp

theorem ways_bounds {t : A → ℕ} (ht : Typical I p t) :
    exp (Fintype.card I * entropy p) ≤ ((Fintype.card I:ℝ)+1)^Fintype.card A * ways I t ∧
      ways I t ≤ exp (Fintype.card I * entropy p) := by
  rw [ways_eq p ht,mul_left_comm]
  exact ⟨le_mul_of_one_le_right (exp_pos _).le (mode p t ht),
    mul_le_of_le_one_right (exp_pos _).le (mass_le p t)⟩
end Response.ER.Profile
