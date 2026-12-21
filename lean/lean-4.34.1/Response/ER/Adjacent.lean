module

public import Response.ER.Counts
@[expose] public section
open Filter Finset Real
open scoped Topology
noncomputable section
namespace Response.ER

/- The chromatic number belongs to the integer interval (a,b]. -/
open scoped Classical in
def coloursBetween (a b n : ℕ) (d : ℝ) : ℝ :=
  ∑ s ∈ (pairs n).powerset, if ¬ proper a s ∧ proper b s
    then weight (min 1 (max 0 (d/n))) s else 0

theorem difference {a b : ℕ} (hab : a ≤ b) (n : ℕ) (d : ℝ) :
    coloursBetween a b n d = colorProb b n d - colorProb a n d := by
  classical
  rw [coloursBetween,colorProb,colorProb,← sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  have h : proper a s → proper b s := by
    rintro ⟨c,hc⟩
    exact ⟨Fin.castLE hab ∘ c,fun e he h => hc e he (Fin.castLE_injective hab h)⟩
  split_ifs <;> first | contradiction | simp_all

theorem between {a b : ℕ} {d : ℝ} (hab : a ≤ b) (hd : 0 ≤ d)
    (ha : strictSides a (threshold a)) (hb : strictSides b (threshold b))
    (h₁ : threshold a < d) (h₂ : d < threshold b) :
    Tendsto (fun n => coloursBetween a b n d) atTop (𝓝 1) := by
  simp_rw [difference hab]
  simpa only [sub_zero] using ((hb d hd).1 h₂).sub ((ha d hd).2 h₁)

theorem threshold_step {k : ℕ} (hk : 10000 ≤ k) (hl : 128 ≤ log k) :
    (k:ℝ) < threshold k ∧ threshold k < threshold (k+1) := by
  have hn : (10000:ℝ) ≤ k := by exact_mod_cast hk
  have hstep : log k ≤ log ((k+1:ℕ):ℝ) := log_le_log (by positivity) (by simp)
  have h₁ := (variational_zero hk hl).1
  have h₂ := (variational_zero (by omega : 10000 ≤ k+1) (hl.trans hstep)).1
  constructor
  · apply lt_trans _ h₁.1
    unfold left
    nlinarith
  apply h₁.2.trans
  apply lt_trans _ h₂.1
  unfold right left
  push_cast at hstep ⊢
  nlinarith

theorem eventual_step :
    ∀ᶠ k : ℕ in atTop, (k:ℝ) < threshold k ∧ threshold k < threshold (k+1) := by
  have hl : Tendsto (fun k : ℕ => log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 10000,hl.eventually (eventually_ge_atTop 128)] with k hk hh
  exact threshold_step hk hh
end Response.ER
