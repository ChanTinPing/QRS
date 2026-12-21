module

public import SATDotNorthMinusRead
public import SATDotNorthMinusLong
public import SATDotRayBalance
@[expose] public section

/-! First part of signed-tail accounting. The square on the first slit and
the linear charge on the second are over disjoint sets. The Jensen entry
still reads *all* the physical columns, not the retained matrix only. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Arms
open MeasureTheory Finset
open Response.SAT Response.SATSign.DotMoment
open Response.SATModel.Boundary (prior)
set_option maxHeartbeats 700000

def y (μ : ChannelLaw) (s t : ℕ) := jointDefect prior μ (s-2) t

theorem y_eq (μ : ChannelLaw) {s : ℕ} (hs : 2 ≤ s) (t : ℕ) :
    y μ s t = (mixed μ s t)^2 - priorMoment (s+t)^2 := by
  unfold y jointDefect priorMoment
  rw [Nat.sub_add_cancel hs]

theorem y_le {μ : ChannelLaw} (hc : Calibrated prior μ)
    {s : ℕ} (hs : 2 ≤ s) (t : ℕ) : y μ s t ≤ priorMoment (t+1)^2 := by
  have hm : mixed μ s t ≤ mixed μ 1 t := by
    unfold mixed mono
    apply integral_mono
    · exact compact_int (by fun_prop)
    · exact compact_int (by fun_prop)
    · intro z
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one z.2.property.1 z.2.property.2 (by omega : 1≤s))
        (pow_nonneg z.1.property.1 _)
  have hp : mixed μ 1 t = priorMoment (t+1) := by
    have he := (hc (fun x => x.val^t) (by fun_prop)).2
    simpa only [mixed,mono,priorMoment,gramOldMoment,pow_one,pow_succ',pow_zero,mul_one] using he
  rw [hp] at hm
  have hn := (gramOldMoment_nonneg prior _).trans (calibrated_gram_moment hc s t)
  rw [y_eq μ hs]
  exact (sub_le_self _ (sq_nonneg _)).trans (pow_le_pow_left₀ hn hm 2)

def squared (μ : ChannelLaw) (s t : ℕ) := y μ s t ^ 2 / negWeight s
def cross (μ : ChannelLaw) (s t : ℕ) := y μ s t * negRead μ s t / negWeight s
def shortMass (μ : ChannelLaw) (M : ℕ) :=
  ∑ s ∈ Ico 98 M, ∑ t ∈ range 26, squared μ s t
def crossS (μ : ChannelLaw) (M : ℕ) :=
  ∑ s ∈ Ico 98 M, ∑ t ∈ range 26, cross μ s t
def crossT (μ : ChannelLaw) (M N : ℕ) :=
  ∑ s ∈ Ico 2 M, ∑ t ∈ Ico 26 N, cross μ s t

theorem posWeight {s : ℕ} (hs : 2 ≤ s) : 0 < negWeight s := by
  have hc : (2:ℝ) ≤ s := by exact_mod_cast hs
  unfold negWeight
  exact mul_pos (by linarith) (by linarith)

theorem shortYoung (μ : ChannelLaw) (M : ℕ) :
    2 * crossS μ M ≤ 0.095 * shortMass μ M +
      (1 / 0.095) * (∑ s ∈ Ico 98 M, ∑ t ∈ range 26, negRead μ s t ^ 2 / negWeight s) := by
  unfold crossS shortMass cross squared
  simp only [mul_sum,←sum_add_distrib]
  refine sum_le_sum fun s hs => sum_le_sum fun t _ => ?_
  have hp := posWeight (s:=s) (by have := (mem_Ico.mp hs).1; omega)
  rw [←mul_div_assoc,←mul_div_assoc,←mul_div_assoc,←add_div]
  apply div_le_div_of_nonneg_right _ hp.le
  nlinarith only [sq_nonneg (0.095 * y μ s t - negRead μ s t)]

theorem longLinear {μ : ChannelLaw} (hc : Calibrated prior μ) (M N : ℕ) :
    2 * crossT μ M N ≤ ∑ s ∈ Ico 2 M, ∑ t ∈ Ico 26 N,
      2*priorMoment (t+1)^2*negRead μ s t / negWeight s := by
  unfold crossT cross
  simp only [mul_sum]
  refine sum_le_sum fun s hs => sum_le_sum fun t _ => ?_
  have hp := (mem_Ico.mp hs).1
  rw [←mul_div_assoc,←mul_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (y_le hc hp t) (by norm_num))
      (negRead_nonneg hc s t)) (posWeight hp).le

theorem slit_cost {μ : ChannelLaw} (hc : Calibrated prior μ) {M N : ℕ}
    (hc₁ : (1 / 0.095) * (∑ s ∈ Ico 98 M, ∑ t ∈ range 26,
      negRead μ s t ^ 2 / negWeight s) < 0.00000198)
    (hc₂ : (∑ s ∈ Ico 2 M, ∑ t ∈ Ico 26 N,
      2 * priorMoment (t+1)^2 * negRead μ s t / negWeight s) < 0.00000355) :
    2 * (crossS μ M + crossT μ M N) < 0.095 * shortMass μ M + 0.00000553 := by
  linarith only [hc₁,hc₂,shortYoung μ M,longLinear hc M N]

#print axioms y_le
#print axioms slit_cost
end Response.SATSign.Middle.NorthFinite.Arms

