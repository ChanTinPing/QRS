module

public import Response.Regular.EndpointSets
public import Response.Regular.ScarceAvoidance
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {p M : ℝ}

def endpointPenalty (k m M e : ℝ) :=
  log 1024 + (128000*k*e)*log (1+2*M*exp 1) +
    k*((1+2*M*exp 1)^2 * exp (-m*((9/10)/k)))

theorem hard_endpoint_log (hp : 1-p ≠ 0) (hq : q p (Fintype.card C) ≠ 0)
    (T : Labels C → Labels C → ℝ) (a : Labels C) (hard : hardPair a = true) (d : ℕ)
    (hm : 1 ≤ M) (np : ∀ b, 0 ≤ bareInput p T a 1 b) (unit : ∑ b, bareInput p T a 1 b = 1)
    (scale : 0 ≤ pinScale p d a ∧ pinScale p d a ≤ 512*(Fintype.card C:ℝ)^(pairDegree a))
    (cap : ∀ I ∈ starSets a.1, ∀ J ∈ starSets a.2,
      ((d+1:ℕ):ℝ)*pinActive p T a 1 I J ≤ ((I.card+J.card:ℕ):ℝ)*M)
    {e : ℝ} (few : (scarce a (bareInput p T a 1) (Fintype.card C):ℝ) ≤
      128000*Fintype.card C*e)
    (pos : 0 < starPath (centres (d:=d)) wordPorts (pairedLaw p) T a 1) :
    log (starPath (centres (d:=d)) wordPorts (pairedLaw p) T a 1) ≤
      endpointPenalty (Fintype.card C) ((d+1:ℕ):ℝ) M e := by
  have mp : 0 < M := by linarith
  have scale' := endpoint_sets hp hq T a d hm np scale cap
  have u := scarce_avoidance a hard _ np unit (by positivity : 0 ≤ 2*M*exp 1)
    (Nat.cast_nonneg (α:=ℝ) (d+1)) rfl
  have h := scale'.trans (mul_le_mul_of_nonneg_left u (by positivity))
  have z : pairDegree a = 0 := by
    rcases a with ⟨i,j⟩
    cases i <;> cases j <;> simp [hardPair,pairDegree,missingDegree] at hard ⊢
  rw [z,pow_zero,mul_one] at h
  refine (log_le_log pos h).trans ?_
  unfold endpointPenalty
  have g : log (1024:ℝ) = log 512 + log 2 := by
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [g,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_mul (by positivity) (by positivity),log_exp]
  linarith only [mul_le_mul_of_nonneg_right few (log_nonneg
    (show (1:ℝ) ≤ 1+2*M*exp 1 from le_add_of_nonneg_right (by positivity)))]

end Response.Regular
