module

public import Response.SAT.Cap
public import Response.SAT.Slope
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT
open ER (Law)
open Observation

def partialBill (A B : ChannelLaw) (i : Index) :=
  coeff i.1 * fail A (i.1+2) i.2 * fail B (i.1+2) i.2

def added (d : ℝ) (μ ν : ChannelLaw) := extend (armPair d μ) μ ν

def siteTerm (d : ℝ) (μ : ChannelLaw) (i : Index) :=
  partialBill (armPair d μ) (armPair d μ) i

def marginal (d : ℝ) (μ ν ξ : ChannelLaw) (i : Index) :=
  4*d*(partialBill (armPair d μ) (added d μ ξ) i -
       partialBill (armPair d μ) (added d μ ν) i)

variable {ρ : Law} {μ ν : ChannelLaw} {d u : ℝ}

theorem site_deriv (hd : 0 ≤ d) (μ ν : ChannelLaw) (i : Index) (hu : u ∈ segment) :
    HasDerivWithinAt (fun v => siteTerm d (along μ ν v) i)
      (marginal d (along μ ν u) μ ν i) segment u := by
  have he := fail_deriv hd μ ν hu (i.1+2) i.2
  unfold marginal siteTerm partialBill added
  convert (he.const_mul (coeff i.1)).mul he using 1
  ring

theorem partial_bounds {ρ : Law} {A : ChannelLaw} (h : Calibrated ρ A)
    (B : ChannelLaw) (i : Index) :
    partialBill A B i ∈ Set.Icc (0:ℝ) (cover ρ i) := by
  have hf := fail_unit A (i.1+2) i.2
  have hg := fail_unit B (i.1+2) i.2
  have hh := mul_nonneg (show 0 ≤ coeff i.1 by unfold coeff; positivity) hf.1
  exact ⟨mul_nonneg hh hg.1,(mul_le_of_le_one_right hh hg.2).trans (h.cover_le i)⟩

theorem marginal_bound (hd : 0 ≤ d) (h : Calibrated ρ μ) (ν ξ : ChannelLaw) (i : Index) :
    ‖marginal d μ ν ξ i‖ ≤ 4*d*cover (armPrior d ρ) i := by
  rw [marginal,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ 4*d),Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  obtain ⟨hl,hu⟩ := partial_bounds (h.arm d) (added d μ ν) i
  obtain ⟨ha,hb⟩ := partial_bounds (h.arm d) (added d μ ξ) i
  rw [abs_le]
  constructor <;> linarith

theorem siteTerm_cont (hd : 0 ≤ d) (i : Index) :
    Continuous (fun μ => siteTerm d μ i) := by
  simp only [siteTerm,partialBill,fail_eq,arm_mixed hd,pair_mixed,reversePowers]
  have hh (s t : ℕ) := mixed_cont s t
  fun_prop

end Response.SAT
