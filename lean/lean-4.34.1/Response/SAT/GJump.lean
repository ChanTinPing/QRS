module

public import Response.SAT.GFactorK
@[expose] public section
open MeasureTheory
noncomputable section
namespace Response.SAT.Frame
open ER (Law UnitInterval)
open Green (priors planes Coeff)
open Reflection

abbrev Base := Bool × State
abbrev Draw := Base × UnitInterval
def env (A : ChannelLaw) : Measure Base := Measure.count.prod (coupled A A)
def pool (A : ChannelLaw) (ρ : Law) : Measure Draw := (env A).prod ρ.toMeasure
def Live (s : State) := 0 < s.1.1.val ∧ 0 < s.2.1.val
def post (b : Base) := planes b.1 b.2
def pre (b : Base) := priors b.1 b.2

instance (A : ChannelLaw) : IsFiniteMeasure (env A) := by
  unfold env coupled
  infer_instance

instance (A : ChannelLaw) (ρ : Law) : IsFiniteMeasure (pool A ρ) := by
  unfold pool
  infer_instance

theorem live_ae {A : ChannelLaw} (h : SafeArm A) : ∀ᵐ b ∂env A, Live b.2 :=
  Measure.quasiMeasurePreserving_snd.ae
    ((Measure.quasiMeasurePreserving_fst.ae h.1).and
      (Measure.quasiMeasurePreserving_snd.ae h.1))

theorem live_good {b : Base} (h : Live b.2) (j : Domain) (Z : UnitInterval) :
    Good (pre b) (1-v j*Z.val) :=
  real_good ⟨h.1,b.2.1.1.property.2⟩ ⟨h.2,b.2.2.1.property.2⟩ (prior_mem j Z) b.1

def Viable (j : Domain) (z : Draw) :=
  Good (post z.1) (u j) ∧ Good (pre z.1) (1-v j*z.2.val)
open Classical in
def jump (j : Domain) (z : Draw) : Domain :=
  if h : Viable j z then dest h.1 h.2 else j
open Classical in
def rate (c : ℝ) (w : Domain → ℝ) (j : Domain) (z : Draw) : ℝ :=
  if Viable j z then c*(step (post z.1) (pre z.1) j z.2*w (jump j z)/w j) else 0

def kernel (c : ℝ) (w : Domain → ℝ) (i j : Domain) (z : Draw) (Y : UnitInterval) :=
  c*(raw (post z.1) (pre z.1) i j Y z.2 / (w i*w j))

variable {ρ : Law} {w : Domain → ℝ} {c : ℝ}
theorem rate_nn (hc : 0 ≤ c) (g : Gauge w) (j : Domain) (z : Draw) :
    0 ≤ rate c w j z := by
  unfold rate
  split
  next h => exact mul_nonneg hc (div_nonneg (mul_nonneg (step_nn h.1 h.2)
    (g.pos _).le) (g.pos _).le)
  exact le_rfl

theorem collapse (ρ : Law) (g : Gauge w) (c : ℝ) (i j : Domain) {z : Draw} (h : Live z.1.2) :
    (∫ Y, kernel c w i j z Y ∂ρ.toMeasure) =
      rate c w j z*K ρ w i (jump j z) := by
  unfold kernel rate
  split
  next hv =>
    rw [integral_const_mul,raw_int ρ g hv.1 hv.2,mul_assoc]
    simp only [jump,dite_eq_left hv]
  next hv =>
    obtain hk|hk := real_or_zero z.1.2.1.2.property z.1.2.2.2.property j.1.property z.1.1
    · exact (hv ⟨hk,live_good h j z.2⟩).elim
    change det (post z.1) = 0 at hk
    simp [vanish hk]

end Response.SAT.Frame
