module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section

/-! The exact one-socket response from ER I, including the lower bound for
the denominator. A state records exactly the colours still absent. -/
noncomputable section
open Finset
namespace Response.ER

variable {k : ℕ}
abbrev State (k : ℕ) := Finset (Fin k)
def step (u : ℝ) (f : State k → ℝ) (s : State k) : ℝ :=
  u * f s + (1 - u) / k * ∑ c : Fin k, f (s.erase c)

def eval : List ℝ → (State k → ℝ) → ℝ
  | [], f => f univ
  | u :: us, f => eval us (step u f)

def live (s : State k) : ℝ := if s.card = 0 then 0 else 1
def many (s : State k) : ℝ := if 2 ≤ s.card then 1 else 0
def Z (k : ℕ) (us : List ℝ) := eval us (@live k)
def Y (k : ℕ) (us : List ℝ) := eval us (@many k)
def beta (k : ℕ) (us : List ℝ) := Y k us / Z k us
def q (k : ℕ) (u v : ℝ) := 1 - (1-u)*(1-v)/k

theorem linear (us : List ℝ) (a b : ℝ) (f g : State k → ℝ) :
    eval us (fun s => a * f s + b * g s) = a * eval us f + b * eval us g := by
  induction us generalizing f g with
  | nil => rfl
  | cons u us ih =>
    have e : step u (fun s => a * f s + b * g s) =
        fun s => a * step u f s + b * step u g s := by
      funext s
      simp only [step, sum_add_distrib, ← mul_sum]
      ring
    rw [eval, e, ih, eval, eval]

theorem eval_mono (us : List ℝ) (hu : ∀ u ∈ us, 0 ≤ u ∧ u ≤ 1)
    (f g : State k → ℝ) (h : ∀ s, f s ≤ g s) : eval us f ≤ eval us g := by
  induction us generalizing f g with
  | nil => exact h _
  | cons u us ih =>
    obtain ⟨h₁,h₂⟩ := hu u (by simp)
    apply ih (fun v hv => hu v (by simp [hv]))
    intro s
    exact add_le_add (mul_le_mul_of_nonneg_left (h s) h₁)
      (mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => h (s.erase c))
        (div_nonneg (sub_nonneg.mpr h₂) (Nat.cast_nonneg _)))

theorem normalize (hk : 2 ≤ k) (us : List ℝ) (a : ℝ) :
    eval us (fun _ : State k => a) = a := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have h : step u (fun _ : State k => a) = fun _ => a := by
      funext s
      simp [step]
      field_simp
      ring
    rw [eval, h, ih]

theorem step_live (hk : 2 ≤ k) (u : ℝ) : step u (@live k) =
    fun s => (1 - (1-u)/k) * live s + ((1-u)/k) * many s := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  funext s
  by_cases h : s.card = 0
  · have hs := card_eq_zero.mp h
    simp [hs, step, live, many]
  by_cases ho : s.card = 1
  · obtain ⟨x, rfl⟩ := card_eq_one.mp ho
    have e : ∀ c : Fin k, live (({x} : State k).erase c) =
        1 - (if c = x then (1:ℝ) else 0) := by
      intro c
      by_cases hc : c = x
      · simp [hc, live]
      · simp [live, hc]
    simp only [step, e, sum_sub_distrib]
    simp [many, live]
    field_simp
    ring
  · have e : ∀ c : Fin k, live (s.erase c) = 1 := by
      intro c
      unfold live
      by_cases hc : c ∈ s
      · rw [card_erase_of_mem hc, ite_eq_right (by omega)]
      · rw [erase_eq_of_notMem hc, ite_eq_right h]
    simp only [step,e]
    simp [live, many, h, show 2 ≤ s.card by omega]
    field_simp
    ring

theorem response (hk : 2 ≤ k) (us : List ℝ) (u : ℝ) :
    Z k (u :: us) = (1-(1-u)/k) * Z k us + ((1-u)/k) * Y k us := by
  unfold Z Y
  rw [eval,step_live hk,linear]

theorem bounds (hk : 2 ≤ k) (us : List ℝ) (hu : ∀ u ∈ us, 0 ≤ u ∧ u ≤ 1) :
    0 ≤ Y k us ∧ Y k us ≤ Z k us ∧ Z k us ≤ 1 := by
  refine ⟨(normalize hk us 0).symm.le.trans (eval_mono us hu _ _ ?_),
    eval_mono us hu _ _ ?_, (eval_mono us hu _ _ ?_).trans (normalize hk us 1).le⟩
  · intro s; simp [many]; split <;> norm_num
  · intro s; simp only [live,many]; split_ifs <;> norm_num
    omega
  · intro s; simp [live]; split <;> norm_num

theorem lower (hk : 2 ≤ k) (us : List ℝ) (hu : ∀ u ∈ us, 0 ≤ u ∧ u ≤ 1) :
    (1-1/(k:ℝ))^us.length ≤ Z k us := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  induction us with
  | nil => simp [Z,eval,live,show k ≠ 0 by omega]
  | cons u us ih =>
    obtain ⟨ha,hb⟩ := hu u (by simp)
    have hs := fun v hv => hu v (List.mem_cons_of_mem u (a := v) hv)
    obtain ⟨hy,hyz,_⟩ := bounds hk us hs
    rw [List.length_cons, pow_succ, mul_comm, response hk]
    exact le_add_of_le_of_nonneg
      (mul_le_mul (sub_le_sub_left (div_le_div_of_nonneg_right (by linarith : 1-u ≤ 1) hp.le) _)
        (ih hs) (pow_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))) _)
        (sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))))
      (mul_nonneg (div_nonneg (by linarith) hp.le) hy)

theorem factor (hk : 2 ≤ k) (us : List ℝ) (hu : ∀ u ∈ us, 0 ≤ u ∧ u ≤ 1)
    (v : ℝ) : Z k (v :: us) = Z k us * q k (beta k us) v := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  have hz : 0 < Z k us := lt_of_lt_of_le
    (pow_pos (sub_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith))) _) (lower hk us hu)
  rw [response hk]
  unfold q beta
  field_simp
  ring
theorem beta_mem (hk : 2 ≤ k) (us : List ℝ) (hu : ∀ u ∈ us, 0 ≤ u ∧ u ≤ 1) :
    0 ≤ beta k us ∧ beta k us ≤ 1 := by
  obtain ⟨hy,hyz,_⟩ := bounds hk us hu
  unfold beta
  exact ⟨div_nonneg hy (hy.trans hyz), div_le_one_of_le₀ hyz (hy.trans hyz)⟩

theorem beta_nil (hk : 2 ≤ k) : beta k [] = 1 := by
  simp [beta, Z, Y, eval, many, live, hk, show k ≠ 0 by omega]

end Response.ER

