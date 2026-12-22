module

public import TrueFourCycleIndependentOffShortFullPrefixProjection
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory intervalIntegral
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Interval
noncomputable section

theorem off_native_guarded_dial_continuous (T : Finset Offer) (good : ℕ→Graph→Prop)
    (F : Graph→ℝ→ℝ) (hF : ∀ G,Continuous (F G)) (j : ℕ) :
    ∀ i g, Continuous (fun b=>guardedHostMean T good (fun G=>F G b) j i g) := by
  induction j with
  | zero =>
    intro i g
    by_cases h : good i g
    · simpa only [guardedHostMean,ite_eq_left h] using hF g
    · simpa only [guardedHostMean,ite_eq_right h] using
        (continuous_const : Continuous (fun _ : ℝ=>(0:ℝ)))
  | succ j ih =>
    intro i g
    by_cases h : good i g
    · simp only [guardedHostMean,ite_eq_left h]
      exact (continuous_finsetSum _ (fun t _=>ih (i+1) (removeOffer g t))).div_const _
    · simpa only [guardedHostMean,ite_eq_right h] using
        (continuous_const : Continuous (fun _ : ℝ=>(0:ℝ)))

/-- Dial integration commutes with the literal finite stopped
accepted-state average. The complete path guard is unchanged. -/
theorem off_native_guarded_dial_Fubini (T : Finset Offer) (good : ℕ→Graph→Prop)
    (F : Graph→ℝ→ℝ) (hF : ∀ G,Continuous (F G)) (j : ℕ) :
    ∀ i g, guardedHostMean T good (fun G=>∫ b in (0:ℝ)..1,F G b) j i g =
      ∫ b in (0:ℝ)..1,guardedHostMean T good (fun G=>F G b) j i g := by
  induction j with
  | zero =>
    intro i g
    by_cases h : good i g <;> simp [guardedHostMean,h]
  | succ j ih =>
    intro i g
    by_cases h : good i g
    · simp only [guardedHostMean,ite_eq_left h]
      rw [intervalIntegral.integral_div]
      rw [intervalIntegral.integral_finsetSum (fun t _=>
        (off_native_guarded_dial_continuous T good F hF j (i+1) (removeOffer g t)).intervalIntegrable _ _)]
      exact congrArg (fun u : ℝ=>u / ((liveProposals T g).card:ℝ))
        (Finset.sum_congr rfl (fun t _=>ih (i+1) (removeOffer g t)))
    · simp [guardedHostMean,h]

/-- Per-dial stopped absolute prices imply the integrated signed
cost price; using the bound rather than differentiating through
a randomly chosen cutoff makes the finite diagonal harmless. -/
theorem off_native_guarded_integrated_cost_bound
    (T : Finset Offer) (good : ℕ→Graph→Prop)
    (F : Graph→ℝ→ℝ) (hF : ∀ G,Continuous (F G))
    (j i : ℕ) (g : Graph) (B : ℝ)
    (h : ∀ b∈Set.Icc (0:ℝ) 1,
      guardedHostMean T good (fun G=>|F G b|) j i g≤B) :
    guardedHostMean T good (fun G=>|∫ b in (0:ℝ)..1,(1-b)*F G b|) j i g≤B := by
  refine (off_fresh_short_guarded_host_mono_at_terminal T good _
    (fun G=>∫ b in (0:ℝ)..1,|F G b|) i j g (fun G _ => ?_)).trans ?_
  · show |∫ b in (0:ℝ)..1,(1-b)*F G b|≤∫ b in (0:ℝ)..1,|F G b|
    refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num : (0:ℝ)≤1)).trans ?_
    apply intervalIntegral.integral_mono_on (by norm_num)
      (((continuous_const.sub continuous_id).mul (hF G)).abs.intervalIntegrable _ _)
      ((hF G).abs.intervalIntegrable _ _)
    intro b hb
    change |(1-b)*F G b| ≤ |F G b|
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hb.2)]
    exact (mul_le_mul_of_nonneg_right (show 1-b≤1 by linarith only [hb.1]) (abs_nonneg _)).trans_eq (one_mul _)
  · rw [off_native_guarded_dial_Fubini T good (fun G b=>|F G b|) (fun G=>(hF G).abs)]
    refine (intervalIntegral.integral_mono_on (by norm_num)
      ((off_native_guarded_dial_continuous T good (fun G b=>|F G b|)
        (fun G=>(hF G).abs) j i g).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) h).trans_eq ?_
    simp

end
end JSP960.TrueFourCycle
