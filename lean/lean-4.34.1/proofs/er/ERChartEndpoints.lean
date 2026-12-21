module

public import ERChartLow
public import ERChartHigh
public import ERChartAnchor
public import ERChartEdgeAnchor
public import Response.ER.Monotone
@[expose] public section

/-! The low endpoint gives zero and the high endpoint gives exactly
minus the scalar potential. Both estimates are for the actual
stationary probability measure on the compact chart. -/
noncomputable section
namespace Response.ERLower.Chart
open MeasureTheory Finset Filter Response.ER QRSColour Response.ER.Probe
open scoped Classical Topology

variable {k n : ℕ} {d : ℝ} (hk : 2 ≤ k)

variable {P : ER.Law} {μ : ProbabilityMeasure (T k)}

theorem flat_value (a : ∀ᵐ t ∂μ.toMeasure, ∀ i, t.2.val i = (1-t.1.val)/(k:ℝ)) :
    value hk d μ = 0 := by
  unfold value
  simp only [flat_star hk _ a,flat_edge hk a,mul_zero,tsum_zero,sub_zero]

theorem pure_value (h : Balanced P μ)
    (a : ∀ᵐ t ∂μ.toMeasure, ∃ b, (col k).letter t = revealedLetter b) :
    value hk d μ = -phi k d P := by
  unfold value phi
  simp only [pure_star hk _ h a,pure_edge hk h a,mul_neg,tsum_neg]
  ring

include hk in
theorem score_phi (hw : wild P ≤ 1/((k:ℝ)-1)) (hs : 0 < ER.score k d) :
    0 < phi k d P := by
  have hb : BddBelow (phi k d '' tests k) := by
    by_contra hn
    exact hs.ne' (Real.sInf_of_not_bddBelow hn)
  have kn : 0 ≤ (k:ℝ)-1 := by
    have h : (2:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  exact hs.trans_le (csInf_le hb ⟨P,hw.trans (div_le_div_of_nonneg_right (by norm_num) kn),rfl⟩)

theorem low_value (hd : 0 < d) (hL : 10000 ≤ Real.log k)
    (lo : 1.9999*(k:ℝ)*Real.log k ≤ d) (hi : d ≤ 2.0001*(k:ℝ)*Real.log k)
    (hw : wild P ≤ 1/((k:ℝ)-1)) (h : Balanced P μ) (hp : Push hk d μ μ) (low : Low μ) :
    value hk d μ ≤ 0 :=
  (flat_value hk (low_flat hk hd hL lo hi hw h hp low)).le

theorem high_value (hd : 0 < d) (hL : 10000 ≤ Real.log k)
    (lo : 1.9999*(k:ℝ)*Real.log k ≤ d) (hi : d ≤ 2.0001*(k:ℝ)*Real.log k)
    (hw : wild P ≤ 1/((k:ℝ)-1)) (h : Balanced P μ) (hp : Push hk d μ μ)
    (high : High μ) (hs : 0 < ER.score k d) :
    value hk d μ ≤ 0 := by
  rw [pure_value hk h (high_pure hk hd hL lo hi hw h hp high)]
  exact neg_nonpos.mpr (score_phi hk hw hs).le

#print axioms low_value
#print axioms high_value
end Response.ERLower.Chart
