module

public import Response.ER.Empirical
public import Response.Regular.Sockets
@[expose] public section

open Finset Real Filter Topology Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular
variable {X J A V I : Type} [Fintype X] [Fintype J] [Fintype A] [DecidableEq A]
  [Fintype V] [DecidableEq X] [Fintype I]

def letterCounts (f : X → J → A) (x : X) (a : A) := histogram (f x) a
def joinedCounts (f : X → J → A) (t : X → ℕ) (a : A) := ∑ x, t x * letterCounts f x a

omit [Fintype A] in
theorem hist_join (f : X → J → A) (v : V → X) (e : I ≃ V × J) :
    histogram (fun i => f (v (e i).1) (e i).2) = joinedCounts f (histogram v) := by
  funext a
  unfold joinedCounts letterCounts
  rw [hist_sum,Equiv.sum_comp e (fun i => if f (v i.1) i.2 = a then 1 else 0),
    Fintype.sum_prod_type]
  simp only [hist_sum,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm (f:=fun x i => if v i = x then ∑ j, if f x j = a then 1 else 0 else 0)]
  simp

def inducedLaw [Nonempty J] (f : X → J → A) (l : Probe.Law X) : Probe.Law A where
  w a := (∑ x, l.w x * letterCounts f x a) / Fintype.card J
  nonneg a := div_nonneg (sum_nonneg fun x _ =>
    mul_nonneg (l.nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  total := by
    rw [← sum_div,sum_comm]
    have h (x) : ∑ a, (letterCounts f x a:ℝ) = Fintype.card J := by
      simp only [letterCounts,hist_sum,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
      rw [sum_comm]
      simp
    simp only [← mul_sum,h,← sum_mul,l.total,one_mul]
    exact div_self (by positivity)

omit [DecidableEq X] in
theorem joined_type [Nonempty J] (f : X → J → A) {l : Probe.Law X} {t : X → ℕ}
    (ht : Typical V l t) (e : I ≃ V × J) :
    Typical I (inducedLaw f l) (joinedCounts f t) := by
  intro a
  simp only [joinedCounts,Nat.cast_sum,Nat.cast_mul,ht _,inducedLaw,
    Fintype.card_congr e,Fintype.card_prod,mul_assoc,← mul_sum]
  rw [mul_div_cancel₀ _ (by positivity)]

def portDiff (f : X → J → A) (rev : A → A) (a : A) (x : X) : ℤ :=
  (letterCounts f x a:ℤ) - letterCounts f x (rev a)

omit [Fintype A] [DecidableEq X] in
theorem joined_symmetric (f : X → J → A) (rev : A → A) (t : X → ℕ)
    (bal : ∀ a, ∑ x, (t x:ℤ) * portDiff f rev a x = 0) (a : A) :
    joinedCounts f t a = joinedCounts f t (rev a) := by
  have b := bal a
  unfold portDiff at b
  simp only [mul_sub,sum_sub_distrib,sub_eq_zero] at b
  unfold joinedCounts
  exact_mod_cast b

end Response.Regular
