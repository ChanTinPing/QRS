module

public import TerminalDegreeAdaptiveDoubleChernoff
public import CriticalQueryTrueRankHits
@[expose] public section

namespace JSP960.TerminalDegreeAdaptive
open Finset CriticalQuery CriticalQuery.Predictable
noncomputable section
variable {Ω A B C : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]

theorem degree_probability_mono_on_support (P : FiniteLaw C) (e f : C→Prop)
    (h : ∀ x,0<P.mass x→e x→f x) :
    probability P e≤probability P f := by
  classical
  unfold probability
  apply sum_le_sum
  intro x _
  by_cases hp : 0<P.mass x
  · by_cases he : e x
    · simp [he,h x hp he]
    · by_cases hf : f x <;> simp [he,hf,P.nonneg x]
  · have heq : P.mass x=0 := le_antisymm (le_of_not_gt hp) (P.nonneg x)
    simp [heq]

/-- Lower and upper censored indicators may depend on all observations in
earlier trials; the seed vector is nevertheless independent of the
*entire* underlying physical terminal graph. Both assertions are encoded
as two exact marginals of a single finite experiment. -/
theorem terminal_degree_double_chernoff_from_censored_joint
    [DecidableEq Ω] [DecidableEq A] [DecidableEq B]
    (P : FiniteLaw Ω) (S : FiniteLaw A) (F : FiniteLaw C)
    (k : List B→FiniteLaw B) (L U : List B→B→Bool) (mark : Ω→A→Bool)
    (n : ℕ) (q δ : ℝ) (hq : 0≤q) (hδ : 0≤δ) (hδ3 : δ≤1/3)
    (truth : C→Ω×Path A n) (record : C→Path B n)
    (hSeed : mapLaw F truth=terminalSeedWitnessLaw P S n)
    (hRead : mapLaw F record=pathLaw k [] n)
    (hLower : ∀ a,(1-δ)*q≤probability (k a) (fun z=>L a z=true))
    (hUpper : ∀ a,probability (k a) (fun z=>U a z=true)≤(1+δ)*q)
    (hBracket : ∀ z,0<F.mass z →
      degreeTrialCount L n [] (record z)≤terminalTruthTrialCount mark n (truth z) ∧
        terminalTruthTrialCount mark n (truth z)≤degreeTrialCount U n [] (record z)) :
    probability P (fun x=>terminalSeedDegreeFraction S mark x≤(1-3*δ)*q ∨
      (1+3*δ)*q≤terminalSeedDegreeFraction S mark x)≤4*Real.exp (-(n:ℝ)*q*δ^2/16) := by
  have hOne : δ≤1 := by linarith
  have hδ0 : 0≤1-δ := by linarith
  have hlQ : (1-δ)*q≤2*q := mul_le_mul_of_nonneg_right (by linarith) hq
  have huQ : (1+δ)*q≤2*q := mul_le_mul_of_nonneg_right (by linarith) hq
  have hL := degree_adaptive_trial_lower k L ((1-δ)*q) q δ hq (mul_nonneg hδ0 hq) hlQ
    hδ hOne hLower n []
  have hU := degree_adaptive_trial_upper k U ((1+δ)*q) q δ hq (by positivity) huQ
    hδ hOne hUpper n []
  rw [show (n:ℝ)*((1-δ)*q-δ*q)=(n:ℝ)*(1-2*δ)*q by ring] at hL
  rw [show (n:ℝ)*((1+δ)*q+δ*q)=(n:ℝ)*(1+2*δ)*q by ring] at hU
  rw [←hRead,probability_push_iff] at hL hU
  apply actual_terminal_degree_double_chernoff P S mark q δ hq hδ hδ3 n
  · rw [←hSeed,probability_push_iff]
    exact (degree_probability_mono_on_support F _ _ (fun z hz ho=>(hBracket z hz).1.trans ho)).trans hL
  · rw [←hSeed,probability_push_iff]
    exact (degree_probability_mono_on_support F _ _ (fun z hz ho=>ho.trans (hBracket z hz).2)).trans hU

#print axioms terminal_degree_double_chernoff_from_censored_joint
end
end JSP960.TerminalDegreeAdaptive
