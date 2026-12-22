module

public import CriticalQueryPredictableRareStop
public import CriticalQueryAdaptiveRootDomination
@[expose] public section

/-!
# True finite-window narrow-generation stopping
The root has first to reach R generations. Spending at most K vertices
on H further generations forces a narrow level, which is inspected at a
genuine stopping time. The conditional survival bound after that inspection
does not require independence from the earlier trajectory or from the first
reach event. This pays K/H as the width instead of assuming subcriticality.
-/
namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section
variable {X : Type*} [Fintype X]

theorem first_narrow_exists {T : Type*} (U : Finset T) (w : T→ℝ)
    (hU : U.Nonempty) (K : ℝ) (hK : (∑ i∈U,w i)≤K) :
    ∃ i∈U, w i≤K/U.card := by
  by_contra! hn
  have hh := sum_lt_sum_of_nonempty hU (fun i hi => hn i hi)
  rw [sum_const,nsmul_eq_mul] at hh
  have hC : (U.card:ℝ)≠0 := by exact_mod_cast (card_pos.mpr hU).ne'
  have hcancel : (U.card:ℝ)*(K/U.card)=K := by field_simp
  rw [hcancel] at hh
  exact (not_le_of_gt hh) hK

/-- At the first permitted history, use its actual continuation probability.
Until then use the original fine kernel, without peeking into future layers. -/
def stoppedGate (K : List X→FiniteLaw X) (good : List X→Prop) [DecidablePred good]
    (response : List X→ℝ) : ℕ→List X→ℝ
  | 0,h => if good h then response h else 0
  | n+1,h => if good h then response h else ∑ x, (K h).mass x*stoppedGate K good response n (x::h)

theorem stoppedGate_domination (K : List X→FiniteLaw X) (good : List X→Prop) [DecidablePred good]
    (r s : List X→ℝ) (b : ℝ) (hbound : ∀ h, good h → r h≤b*s h)
    (n : ℕ) (h : List X) :
    stoppedGate K good r n h ≤ b*stoppedGate K good s n h := by
  induction n generalizing h with
  | zero =>
    by_cases hg : good h
    · simpa only [stoppedGate,_root_.ite_eq_left hg] using hbound h hg
    · simp [stoppedGate,hg]
  | succ n ih =>
    by_cases hg : good h
    · simpa only [stoppedGate,_root_.ite_eq_left hg] using hbound h hg
    · simp only [stoppedGate,_root_.ite_eq_right hg,mul_sum]
      apply sum_le_sum
      intro x _
      exact (mul_le_mul_of_nonneg_left (ih (x::h)) ((K h).nonneg x)).trans_eq (by ring)

/-- Success after the actual stopping prefix is weighted by its own true
law. This is a chained bound, not multiplication of marginal successes. -/
theorem stopping_two_stage (p : FiniteLaw X) (ready : X→Prop)
    [DecidablePred ready] (K : List X→FiniteLaw X) (good : List X→Prop) [DecidablePred good]
    (r : List X→ℝ) (b B : ℝ) (hb : 0≤b)
    (hbound : ∀ h, good h → r h≤b)
    (hcap : probability p ready≤B)
    (n : ℕ) :
    (∑ x, if ready x then p.mass x*stoppedGate K good r n [x] else 0) ≤ b*B := by
  have hp1 (h : List X) : stoppedGate K good (fun _ => 1) n h≤1 := by
    induction n generalizing h with
    | zero => simp only [stoppedGate]; split <;> norm_num
    | succ n ih =>
      by_cases hg : good h
      · simp [stoppedGate,hg]
      · simp only [stoppedGate,_root_.ite_eq_right hg]
        exact (sum_le_sum (fun x (_ : x∈univ) => (mul_le_mul_of_nonneg_left (ih (x::h))
          ((K h).nonneg x)).trans_eq (mul_one _))).trans_eq (K h).total
  have hr (h : List X) : stoppedGate K good r n h≤b :=
    (stoppedGate_domination K good r (fun _ => 1) b (fun h hh => by simpa using hbound h hh) n h).trans
      ((mul_le_mul_of_nonneg_left (hp1 h) hb).trans_eq (mul_one _))
  classical
  have ht (x : X) : (if ready x then p.mass x*stoppedGate K good r n [x] else 0) ≤
      if ready x then p.mass x*b else 0 := by
    by_cases hx : ready x
    · rw [ite_eq_left hx,ite_eq_left hx]
      exact mul_le_mul_of_nonneg_left (hr [x]) (p.nonneg x)
    · simp [hx]
  have hh := sum_le_sum (s := (univ : Finset X)) (fun x _ => ht x)
  calc
    _ ≤ ∑ x, if ready x then p.mass x*b else 0 := hh
    _ = probability p ready*b := by
      unfold probability
      rw [sum_mul]
      exact sum_congr rfl fun x _ => by by_cases hx : ready x <;> simp [hx]
    _ ≤ b*B := (mul_le_mul_of_nonneg_right hcap hb).trans_eq (mul_comm _ _)

/-- The R-generation survival prefactor is of order 1/R even under
the slightly supercritical dominating mean. Longer time uses the narrow
gate, not this bound with R replaced naïvely by H R. -/
theorem nearcritical_power_R (ν C : ℝ) (R : ℕ) (hν0 : 0≤ν) (hC : 0≤C)
    (hR : 0<R) (hν : ν≤1+C/R) : ν^(R+1)≤Real.exp (2*C) := by
  have hs : (0:ℝ)<R := by exact_mod_cast hR
  have hd : ν≤Real.exp (C/R) := hν.trans (by simpa only [add_comm] using Real.add_one_le_exp (C/R))
  apply (pow_le_pow_left₀ hν0 hd _).trans
  rw [← _root_.Real.exp_natCast_mul]
  apply Real.exp_le_exp.mpr
  have hSR : (1:ℝ)≤R := by exact_mod_cast hR
  have he : (R:ℝ)+1≤2*R := by linarith
  have hh := mul_le_mul_of_nonneg_right he (show 0≤C/R by positivity)
  push_cast
  exact hh.trans_eq (by field_simp [hs.ne'])

#print axioms first_narrow_exists
#print axioms stopping_two_stage
#print axioms nearcritical_power_R
end
end JSP960.CriticalQuery.Predictable
