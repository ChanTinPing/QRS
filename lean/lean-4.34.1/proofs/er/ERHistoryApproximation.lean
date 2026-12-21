module

public import ERHistoryTolerance
public import ERReverseLimit
public import ERFixedBills
@[expose] public section

/-! At any sufficiently large cutoff there is a depth at which the
actual calibrated fixed reports obey the one-sided scalar comparison.
The choice is made before the reports are known. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Filter MeasureTheory Finset Response.ER Response.ER.Probe Macro ReportFixed Information
open scoped Classical Topology

variable {l k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)

variable {P : ER.Law} (fixed : Fixed hk hd P l)
    (win : SoftWindow ((k:ℝ)-1) d) (small : wild P ≤ 1/((k:ℝ)-1))
    (cut : 1/2 ≤ normalizer d l)

include fixed win small cut in
theorem tree_approx (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, Approximation hd hk (tree hk hd P l n) ε := by
  obtain ⟨δ,η,pos,one,pη,paid⟩ := regularizer k l he
  filter_upwards [reverse_factor hd hk fixed win small cut η pη,
    (loss_tree hd hk fixed win small cut).eventually (gt_mem_nhds (half_pos he))]
    with n rev loss
  intro Γ fallback cal fix
  obtain ⟨t,keep,low⟩ := rev Γ fallback cal fix.symm
  have reveal := fixed_reveals hd hk fixed n Γ fallback fix.symm
  refine ⟨t,(report_scalar hd hk _ t (tree_exact hk hd fixed n).2 keep cal reveal pos one).trans ?_⟩
  have cmp := mul_le_mul_of_nonneg_left low (show 0 ≤ 4*(1+|Real.log δ|) by positivity)
  change entropyLoss hk (tree hk hd P l n) < ε/2 at loss
  unfold priorTag at cmp
  unfold portLaw
  linarith only [paid,cmp,loss]

variable (size : 100000000000001 ≤ k) (hl : 129 ≤ Real.log k)
  (hw : d ∈ Set.Icc (ER.left k) (ER.right k))

include size hl hw in
theorem depth_choice :
    ∃ D : ℕ → ℕ, ∀ᶠ l in atTop, Approximation hd hk (chosen hd hk D l) (1/((l:ℝ)+1)) := by
  have h : ∀ᶠ l in atTop, ∃ n, Approximation hd hk
      (tree hk hd (scalar hd hk l) l n) (1/((l:ℝ)+1)) := by
    filter_upwards [scalar_fixed hd hk size hl hw,
      (normalizer_tendsto hd).eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))]
      with l good hi
    exact (tree_approx hd hk good.1 (soft_window size hl hw) good.2 hi.le _ (by positivity)).exists
  let Q (l n : ℕ) := Approximation hd hk (tree hk hd (scalar hd hk l) l n) (1/((l:ℝ)+1))
  refine ⟨fun l => if e : ∃ n, Q l n then e.choose else 0,?_⟩
  filter_upwards [h] with l good
  dsimp only [chosen]
  rw [dite_eq_left (show ∃ n, Q l n from good)]
  exact good.choose_spec

#print axioms depth_choice
end Response.ERLower.WordKernel
