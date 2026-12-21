module

public import ERHistoryStrict
public import ERHistoryApproximation
@[expose] public section

/-! Reduction of actual repair to the empirical recursion residual
and the scalar score on strictly positive reference experiments. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Filter MeasureTheory Finset Response.ER Response.ER.Probe Macro ReportFixed Information
open scoped Classical Topology

variable {l k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)

def scalarBound (ε : ℝ) :=
  ∀ (t : Half H.J k → Letters hd hk H) {Γ : Channel (Letters hd hk H)} (K : Reader Γ),
    K.strict → experimentScore hd hk H t K ≤ ε

def ScalarSign :=
  ∀ ε > 0, ∀ᶠ l in atTop, ∀ H : History l, Exact hk hd (scalar hd hk l) H → scalarBound hd hk H ε

theorem fixed_approx {ε η : ℝ} (a : Approximation hd hk H ε)
    (b : scalarBound hd hk H η) {δ : ℝ} (pay : η + ε ≤ δ) :
    FixedPrice hd (actual hd hk H) (reflectTag hd hk H) δ := by
  let p := portLaw hd hk H
  let fallback : Posterior (Letters hd hk H) := ⟨p.w,p.nonneg,p.total⟩
  refine ⟨fallback,fun Γ cal fix => ?_⟩
  obtain ⟨t,h⟩ := a Γ fallback cal fix
  exact h.trans ((add_le_add_left (score_of_strict hd hk H t _ (b t)) ε).trans pay)

variable (size : 100000000000001 ≤ k) (hl : 129 ≤ Real.log k)
  (hw : d ∈ Set.Icc (ER.left k) (ER.right k))

include size hl hw in
theorem repair_of_scalar [NeZero k]
    (res : ∀ D, ∀ᶠ l in atTop, ResidualAt hd (population hd hk D l) (reversal hd hk D l))
    (s : ScalarSign hd hk) : RawRepair k d := by
  obtain ⟨D,choice⟩ := depth_choice hd hk size hl hw
  refine repair_of_billing hd hk size hl hw D (bill_of_fixed hd _ _ (res D) ?_)
  intro ε he
  have lim : Tendsto (fun l : ℕ => 1/((l:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [choice,s _ (half_pos he),chosen_exact hd hk size hl hw D,
    lim.eventually (gt_mem_nhds (half_pos he))] with l a h ex lo
  exact fixed_approx hd hk _ a (h _ ex) (by linarith)

#print axioms repair_of_scalar
end Response.ERLower.WordKernel
