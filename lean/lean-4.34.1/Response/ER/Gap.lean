module

public import Response.ER.Profile
public import Response.ER.Series
@[expose] public section
open Real Finset
noncomputable section
namespace Response.ER.Delay

theorem envelope {B D : ℝ} (hd : 0 < D)
    (he : ∀ u : ℕ, 0 < u → profile B u ≤ D * (u:ℝ) ^ (-(83:ℝ)/80))
    {r M : ℕ} (hr : 0 < r) (hrm : r ≤ M)
    {w : ℝ} (hw : w ≤ exp (2*B)) :
    (∑ u ∈ Ico r M, (cost B u * w + 2*small B u * u)) +
      (cost B M * ((M:ℝ)*w) + 2*small B M * M) ≤
      29 * D * (r:ℝ)^(-(3:ℝ)/80) := by
  have hM := hr.trans_le hrm
  have hM' : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have h₁ : ∑ u ∈ Ico r M, (cost B u * w + 2*small B u * u) ≤
      D * (28 * (r:ℝ)^(-(3:ℝ)/80)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (series hr hrm) hd.le)
    rw [mul_sum]
    apply sum_le_sum
    intro u hu
    apply le_trans _ (he _ (hr.trans_le (mem_Ico.mp hu).1))
    exact add_le_add (mul_le_mul_of_nonneg_left hw (cost_pos _ _)) le_rfl
  have h₂ : cost B M * ((M:ℝ)*w) + 2*small B M * M ≤ D * (r:ℝ)^(-(3:ℝ)/80) := by
    calc
      _ ≤ (M:ℝ)*profile B M := by
        unfold profile
        have h := mul_le_mul_of_nonneg_left hw (mul_nonneg (cost_pos B M) (Nat.cast_nonneg M))
        have h' := le_mul_of_one_le_left (show 0 ≤ 2*small B M*(M:ℝ) by
          have := small_pos B M; positivity) hM'
        linarith only [h,h']
      _ ≤ (M:ℝ)*(D * (M:ℝ)^(-(83:ℝ)/80)) := mul_le_mul_of_nonneg_left (he _ hM) (by positivity)
      _ = D * (M:ℝ)^(-(3:ℝ)/80) := by
        rw [mul_left_comm,show -(3:ℝ)/80 = 1 + -83/80 by norm_num,
          Real.rpow_add (by positivity),Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hrm) (by norm_num)) hd.le
  linarith only [h₁,h₂]

theorem delay (B : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {V C : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
      [Fintype C] [DecidableEq C] (T : Finset C), T.card = 3 →
      ∀ {M : ℕ}, (M:ℝ) ≤ B * Fintype.card V → ∀ (v : V) (j r : ℕ), 0 < r → r ≤ M →
      ∑ m ∈ range M, H (draw V) (lost C j * H (draw V) (live C v j) r) m ∅ ≤
        K * (r:ℝ)^(-(3:ℝ)/80) := by
  obtain ⟨D,hd,he⟩ := profile_bound B
  refine ⟨29*D,by positivity,?_⟩
  intro V C _ _ _ _ _ T hc M hM v j r hr hrm
  have h := integrated (skip v) (live C v j) ∅ _ chance_nonneg
    (cost B) (fun u => 2*small B u) (cost_pos B)
    (fun u => mul_nonneg (by norm_num) (small_pos B u))
    (by intro G; unfold live; split <;> simp) (by intro G; unfold live; split <;> simp)
    (live_step v j) (query_bound T hc hM v j) hrm
  rw [(agree v (base_stable v j) r).1] at h
  exact h.trans (envelope hd he hr hrm (inflation hM).1)
end Response.ER.Delay
