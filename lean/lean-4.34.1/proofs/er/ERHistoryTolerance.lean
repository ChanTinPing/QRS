module

public import ERHistoryScore
@[expose] public section

/-! Choose the entropy regularization after fixing the cutoff. The
reverse-reader and mixture errors can then go to zero at fixed cutoff. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Filter MeasureTheory Finset Response.ER Response.ER.Probe Macro ReportFixed Information
open scoped Classical Topology

variable {l k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)

def Approximation (ε : ℝ) :=
  ∀ (Γ : Channel (Letters hd hk H)) (fallback : Posterior (Letters hd hk H))
    (cal : Calibrated Γ (portLaw hd hk H)),
    macroUpdate hd (actual hd hk H) (reflectTag hd hk H) fallback Γ = Γ.val →
    ∃ t : Half H.J k → Letters hd hk H,
      reportScore (actual hd hk H) (reflectTag hd hk H) (tag hd l) (portLaw hd hk H) Γ ≤
        experimentScore hd hk H t (reference hd hk H cal) + ε

theorem regularizer (k l : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ η : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < η ∧
      4*(1+|Real.log δ|)*η + 3*↑((k+1)^(l+2) : ℕ)*δ ≤ ε/2 := by
  let m := (↑((k+1)^(l+2) : ℕ) : ℝ)
  let δ := min 1 (ε/4/(3*m))
  have pos : 0 < m := by unfold m; positivity
  have p : 0 < δ := by unfold δ; positivity
  have b : 3*m*δ ≤ ε/4 := (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  let c := 4*(1+|Real.log δ|)
  have a : 0 < c := by unfold c; positivity
  refine ⟨δ,ε/4/c,p,min_le_left _ _,by positivity,?_⟩
  change c * (ε/4/c) + 3*m*δ ≤ ε/2
  rw [mul_div_cancel₀ _ a.ne']
  linarith

variable {P : ER.Law} (fixed : Fixed hk hd P l)
    (win : SoftWindow ((k:ℝ)-1) d) (small : wild P ≤ 1/((k:ℝ)-1))
    (cut : 1/2 ≤ normalizer d l)

include fixed win small cut in
theorem loss_tree :
    Tendsto (fun n => entropyLoss hk (tree hk hd P l n)) atTop (𝓝 0) := by
  apply loss_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)) (fun _ => (spread_range _).1) ?_
  exact spread_tree hd hk fixed win small cut

#print axioms loss_tree
end Response.ERLower.WordKernel
