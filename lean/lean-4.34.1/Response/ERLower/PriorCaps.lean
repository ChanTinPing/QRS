module

public import Response.ERLower.PosteriorRead
@[expose] public section

/-! The vertex-normalization window needs no colour-symmetry lemma.
An upper bound on individual absence and a lower bound on validity
control the actual normalized output's full quadratic norm. -/
open Finset Real Response.ER
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
open Response.ER.Channel
variable {k : ℕ}

theorem X_le_A (ps : List (Letter k)) (a : Fin k) : Channel.X ps a ≤ Channel.A ps a := by
  apply Channel.mono
  intro s
  by_cases h : s = {a}
  · subst s; simp
  · simp only [h,ite_false]
    split <;> norm_num

theorem wild_second_bound (ps : List (Letter k)) : Wild ps ≤ (missingSum ps)^2/2 := by
  have h (s : State k) : many s ≤ ((s.card:ℝ)^2-(s.card:ℝ))/2 := by
    unfold many
    split
    · rename_i he
      have hh : (2:ℝ) ≤ (s.card:ℝ) := by exact_mod_cast he
      nlinarith only [mul_nonneg (show (0:ℝ) ≤ s.card-2 by linarith)
        (show (0:ℝ) ≤ s.card+1 by positivity)]
    · rename_i he
      rcases (show s.card=0 ∨ s.card=1 by omega) with j|j <;> simp [j]
  have hh := Channel.mono ps h
  have e : E ps (fun s => ((s.card:ℝ)^2-(s.card:ℝ))/2) =
      (E ps (fun s => ((s.card:ℝ)^2))-E ps (fun s => (s.card:ℝ)))/2 := by
    have e (s : State k) : ((s.card:ℝ)^2-(s.card:ℝ))/2 =
      (1/2)*(s.card:ℝ)^2 + (-1/2)*(s.card:ℝ) := by ring
    simp_rw [e,Channel.linear]
    ring
  rw [e,← missingSum_eq] at hh
  exact hh.trans (by linarith [missing_second ps])

theorem raw_caps (ps : List (Letter k)) {a b : ℝ}
    (h : ∀ c,Channel.A ps c ≤ a) (_ha : 0 ≤ a)
    (hb : max a (((k:ℝ)*a)^2/2) ≤ b) :
    ∀ c,rawLetter ps c ≤ b := by
  intro c
  cases c with
  | none =>
    have hs : missingSum ps ≤ (k:ℝ)*a := by
      unfold missingSum
      exact (sum_le_sum (fun c _ => h c)).trans_eq (by simp)
    have hh : (missingSum ps)^2 ≤ ((k:ℝ)*a)^2 :=
      pow_le_pow_left₀ (sum_nonneg (fun c _ => hit_nn ps c)) hs 2
    change Wild ps ≤ b
    exact (wild_second_bound ps).trans ((div_le_div_of_nonneg_right hh (by norm_num)).trans
      ((le_max_right _ _).trans hb))
  | some c => exact (X_le_A ps c).trans ((h c).trans ((le_max_left _ _).trans hb))

theorem prior_norm_bound (ps : List (Letter k)) {a b L : ℝ}
    (h : ∀ c,Channel.A ps c ≤ a) (ha : 0 ≤ a)
    (hb : max a (((k:ℝ)*a)^2/2) ≤ b) (hL : 0 < L) (hz : L ≤ Channel.Z ps) :
    (∑ c,(normalizedLetter ps c)^2) ≤ b/L := by
  have hbn : 0 ≤ b := ha.trans ((le_max_left _ _).trans hb)
  have hc (c) : normalizedLetter ps c ≤ b/L := by
    unfold normalizedLetter
    exact (div_le_div_of_nonneg_right (raw_caps ps h ha hb c) (hL.le.trans hz)).trans
      (div_le_div_of_nonneg_left hbn hL hz)
  calc
    _ ≤ ∑ c, (b/L)*normalizedLetter ps c := by
      apply sum_le_sum
      intro c _
      simpa only [sq] using mul_le_mul_of_nonneg_right (hc c) (normalized_letter_nn ps c)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_of_le_one_right (div_nonneg hbn hL.le) (normalized_sum_le ps)

theorem A_exp_bound (ps : List (Letter k)) (a : Fin k) :
    Channel.A ps a ≤ exp (-(ps.map (fun p => p.p a)).sum) := by
  induction ps with
  | nil => simp [Channel.A,E]
  | cons p ps ih =>
    rw [hit_append,List.map_cons,List.sum_cons,neg_add,exp_add]
    refine mul_le_mul ?_ ih (hit_nn ps a) (exp_pos _).le
    linarith [add_one_le_exp (-p.p a)]

end Response.ERLower

#print axioms Response.ERLower.prior_norm_bound
