module

public import Response.SAT.Mix
public import Response.SAT.Bin
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
@[expose] public section
open MeasureTheory Real Finset
noncomputable section
namespace Response.SAT
abbrev segment := Set.Icc (0:ℝ) 1
variable {u : ℝ} {μ ν : ChannelLaw}

theorem reverse_deriv {f : ℝ → ℕ → ℕ → ℝ} {g h : ℕ → ℕ → ℝ} {c : ℝ}
    (hd : ∀ s t, HasDerivWithinAt (fun v => f v s t) (c*(g s t-h s t)) segment u)
    (s t : ℕ) :
    HasDerivWithinAt (fun v => reversePowers (f v) s t)
      (c*(reversePowers g s t - reversePowers h s t)) segment u := by
  unfold reversePowers
  simp only [← Finset.sum_sub_distrib,Finset.mul_sum]
  apply HasDerivWithinAt.fun_sum
  intro i _
  apply HasDerivWithinAt.fun_sum
  intro j _
  convert (hd i j).const_mul (bin s i * bin t j) using 1
  ring

theorem along_mixed (μ ν : ChannelLaw) (hu : u ∈ segment) (s t : ℕ) :
    HasDerivWithinAt (fun v => mixed (along μ ν v) s t)
      (mixed ν s t - mixed μ s t) segment u := by
  have hx := (((hasDerivAt_id' u).const_sub (1:ℝ)).mul_const (mixed μ s t)).add
    ((hasDerivAt_id' u).mul_const (mixed ν s t))
  have he (v : ℝ) (hv : v ∈ segment) : mixed (along μ ν v) s t =
      (1-v)*mixed μ s t+v*mixed ν s t := by
    rw [along_eq μ ν hv]
    exact mix_integral μ ν _ (mono_cont s t)
  convert hx.hasDerivWithinAt.congr he (he u hu) using 1
  ring

theorem pair_deriv (μ ν : ChannelLaw) (hu : u ∈ segment) (s t : ℕ) :
    HasDerivWithinAt (fun v => mixed (pushPair avoid_cont (along μ ν v) (along μ ν v)) s t)
      (2*(mixed (pushPair avoid_cont (along μ ν u) ν) s t -
         mixed (pushPair avoid_cont (along μ ν u) μ) s t)) segment u := by
  simp only [pair_mixed]
  apply reverse_deriv
  intro i j
  convert (along_mixed μ ν hu i j).mul (along_mixed μ ν hu i j) using 1
  ring

def extend (A μ ν : ChannelLaw) := pushPair mult_cont A (pushPair avoid_cont μ ν)

theorem arm_deriv {d : ℝ} (hd : 0 ≤ d) (μ ν : ChannelLaw) (hu : u ∈ segment) (s t : ℕ) :
    HasDerivWithinAt (fun v => mixed (armPair d (along μ ν v)) s t)
      (2*d*(mixed (extend (armPair d (along μ ν u)) (along μ ν u) ν) s t -
        mixed (extend (armPair d (along μ ν u)) (along μ ν u) μ) s t)) segment u := by
  simp only [extend,mult_mixed,arm_mixed hd]
  convert (((pair_deriv μ ν hu s t).sub_const 1).const_mul d).exp using 1
  ring

theorem fail_deriv {d : ℝ} (hd : 0 ≤ d) (μ ν : ChannelLaw) (hu : u ∈ segment) (s t : ℕ) :
    HasDerivWithinAt (fun v => fail (armPair d (along μ ν v)) s t)
      (2*d*(fail (extend (armPair d (along μ ν u)) (along μ ν u) ν) s t -
        fail (extend (armPair d (along μ ν u)) (along μ ν u) μ) s t)) segment u := by
  simp only [fail_eq]
  exact reverse_deriv (arm_deriv hd μ ν hu) s t
end Response.SAT
#print axioms Response.SAT.fail_deriv
