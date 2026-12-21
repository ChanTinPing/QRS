module

public import Response.ER.Iid
@[expose] public section
open Finset Response.ER
noncomputable section
namespace Response.Observation
open ER.Probe (avg)
variable {A : Type} [Fintype A] [DecidableEq A]

def unit (a : A) (i : A) := if a = i then (1:ℕ) else 0

variable (p : Probe.Law A)
def walk : ℕ → ((A → ℕ) → ℝ) → ℝ
  | 0, F => F 0
  | n+1, F => avg p (fun i => walk n (fun v => F (v + unit i)))

theorem constant (n : ℕ) (c : ℝ) : walk p n (fun _ => c) = c := by
  induction n <;> simp [walk, *,Probe.avg_const]

theorem linear (n : ℕ) (F G : (A → ℕ) → ℝ) (c : ℝ) :
    walk p n (fun v => c*F v + G v) = c * walk p n F + walk p n G := by
  induction n generalizing F G with
  | zero => rfl
  | succ n ih =>
    simp only [walk,ih,Probe.add,Probe.scale]

theorem walk_mono (n : ℕ) {F G : (A → ℕ) → ℝ} (h : ∀ v, F v ≤ G v) :
    walk p n F ≤ walk p n G := by
  induction n generalizing F G with
  | zero => exact h _
  | succ n ih => exact Probe.mono p (fun i => ih (fun v => h _))

theorem pointed (n : ℕ) (a : A) (F : (A → ℕ) → ℝ) :
    walk p (n+1) (fun v => (v a:ℝ)*F v) =
      ((n:ℝ)+1)*p.w a*walk p n (fun v => F (v + unit a)) := by
  induction n generalizing F with
  | zero =>
    simp [walk,unit,avg,ite_mul,mul_ite]
  | succ n ih =>
    let G (i : A) (v : A → ℕ) := F (v + unit i)
    have he (i : A) :
        walk p (n+1) (fun v => ((v + unit i) a:ℝ)*F (v + unit i)) =
          (unit i a:ℝ) * walk p (n+1) (G i) +
          ((n:ℝ)+1)*p.w a*walk p n (fun v => F (v + unit i + unit a)) := by
      rw [← show walk p (n+1) (fun v => (v a:ℝ)*G i v) =
          ((n:ℝ)+1)*p.w a*walk p n (fun v => F (v + unit i + unit a)) by
            rw [ih]; simp only [G]; congr 2; funext v; rw [add_right_comm]]
      rw [← linear]
      congr 1
      funext v
      simp only [G,Pi.add_apply,Nat.cast_add]
      ring
    conv_lhs => rw [walk]
    simp only [he,Probe.add,Probe.scale]
    have hx : avg p (fun i => (unit i a:ℝ)*walk p (n+1) (G i)) =
        p.w a * walk p (n+1) (G a) := by
      simp [avg,unit,ite_mul,mul_ite]
    rw [hx,Nat.cast_succ]
    have hu : avg p (fun i => walk p n (fun v => F (v + unit i + unit a))) =
        walk p (n+1) (G a) := rfl
    rw [hu]
    unfold G
    ring
theorem plus (n : ℕ) (F G : (A → ℕ) → ℝ) :
    walk p n (fun v => F v + G v) = walk p n F + walk p n G := by
  simpa only [one_mul] using linear p n F G 1

theorem times (n : ℕ) (F : (A → ℕ) → ℝ) (c : ℝ) :
    walk p n (fun v => c*F v) = c * walk p n F := by
  simpa only [add_zero,constant] using linear p n F (fun _ => 0) c

theorem minus (n : ℕ) (F G : (A → ℕ) → ℝ) :
    walk p n (fun v => F v - G v) = walk p n F - walk p n G := by
  simpa only [neg_one_mul,sub_eq_neg_add,sub_eq_add_neg,add_comm] using linear p n G F (-1)

theorem bin_mean (n : ℕ) (a : A) :
    walk p n (fun v => (v a:ℝ)) = n * p.w a := by
  cases n with
  | zero => simp [walk]
  | succ n => simpa only [mul_one,constant,Nat.cast_succ] using pointed p n a (fun _ => 1)

theorem bin_variance (n : ℕ) (a : A) :
    walk p n (fun v => ((v a:ℝ) - n*p.w a)^2) = n*p.w a*(1-p.w a) := by
  cases n with
  | zero => simp [walk]
  | succ n =>
    have he := pointed p n a (fun v => (v a:ℝ))
    simp only [Pi.add_apply,show unit a a = 1 by simp [unit],Nat.cast_add,Nat.cast_one,
      plus,constant,bin_mean] at he
    have hx (x y : ℝ) : (x-y)^2 = x*x - (2*y)*x + y^2 := by ring
    simp only [hx,plus,minus,times,
      he,constant,bin_mean,Nat.cast_succ]
    ring
end Response.Observation

