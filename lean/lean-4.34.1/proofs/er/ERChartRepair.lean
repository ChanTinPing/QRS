module

public import ERChartPass
public import ERHistorySign
public import ERChartTilt
@[expose] public section

/-! Only stationary maximizers at the untruncated Poisson law
need an analytic sign bound. No scalar stationarity assumption
enters the finite graph calculation. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Filter MeasureTheory Finset Response.ER Response.ER.Probe Macro ReportFixed Information
open scoped Classical Topology ENNReal
open QRSColour

variable {l k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)

variable {n : ℕ}

variable (t : Half H.J k → Letters hd hk H)
    {Γ : Channel (Letters hd hk H)} (K : Reader Γ)
    (hs : Stationary hk H.ν H.U hd H.build)

variable (strict : K.strict)

local instance : IsProbabilityMeasure Γ.val := Γ.property

include hs in
theorem experiment_chart :
    experimentScore hd hk H t K = Chart.clipped hd hk l (inputLaw hd hk H t K strict) := by
  rw [relative_score hd hk H t K hs strict,Chart.clipped,edge_chart]
  simp only [star_chart]

def StationarySign :=
  ∀ P : ER.Law, wild P ≤ 1/((k:ℝ)-1) → transform hk hd.le P = P →
    phi k d P = score k d → ∀ ν, Chart.Balanced P ν → Chart.Push hk d ν ν →
    Chart.value hk d ν ≤ 0

variable (size : 100000000000001 ≤ k) (hl : 129 ≤ Real.log k)
  (hw : d ∈ Set.Icc (ER.left k) (ER.right k))

include size hl hw in
theorem scalar_of_stationary (sign : StationarySign hd hk) : ScalarSign hd hk := by
  obtain ⟨P,small,fixed,price,lim⟩ := scalar_limit hd hk size hl hw
  have bound (μ) (cal : Chart.Balanced P μ) : Chart.value hk d μ ≤ 0 := by
    obtain ⟨ν,bal,best,stat⟩ := Chart.optimizer hk hd fixed.symm cal
    exact (best μ cal).trans (sign P small fixed.symm price ν bal stat)
  intro ε he
  filter_upwards [Chart.uniform_clip hd hk lim bound ε he] with l low
  intro G exactG v Γ K pos
  rw [experiment_chart hd hk G v K exactG.2 pos]
  exact low _ (input_balanced hd hk G v K pos exactG.1)

include size hl hw in
theorem repair_of_stationary [NeZero k]
    (res : ∀ D, ∀ᶠ l in atTop, ResidualAt hd (population hd hk D l) (reversal hd hk D l))
    (sign : StationarySign hd hk) : RawRepair k d :=
  repair_of_scalar hd hk size hl hw res (scalar_of_stationary hd hk size hl hw sign)

#print axioms repair_of_stationary
end Response.ERLower.WordKernel
