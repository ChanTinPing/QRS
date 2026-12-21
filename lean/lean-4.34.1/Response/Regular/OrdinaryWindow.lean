module

public import Response.Overlap.FullGap
public import Response.Regular.ComparisonLimit
public import Response.Regular.Expansion
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

def MiddleBand (k d : ℕ) := |deficit k d-1| ≤ 1/500

theorem ordinary_window {k d : ℕ} (hk : 1000 ≤ (k:ℝ)) (hl : 1001 ≤ log k)
    (m : MiddleBand k d)
    (err : |k*annealed k d - deficit k d/2| ≤ 1/1000) :
    Overlap.Window k d ∧ annealed k d ≤ 0.503/k := by
  have h : 0 < (k:ℝ) := by linarith
  have hp : 0 < (k:ℝ)-1 := by linarith
  obtain ⟨a,b⟩ := abs_le.mp m
  obtain ⟨e,f⟩ := abs_le.mp err
  have g : log k - 1 ≤ log ((k:ℝ)-1) := by
    have l := log_le_log (by positivity) (show (k:ℝ)/2 ≤ k-1 by linarith)
    rw [log_div h.ne' (by norm_num)] at l
    linarith only [l,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have u := log_le_log hp (show (k:ℝ)-1 ≤ k by linarith)
  have z : 0.498 ≤ (k:ℝ)*annealed k d := by linarith only [a,e]
  refine ⟨⟨hk,by linarith,?_,?_,?_⟩,(le_div_iff₀ h).mpr (by linarith only [b,f])⟩
  · rw [le_div_iff₀ hp]
    unfold deficit at b
    linarith only [b,hl,mul_le_mul_of_nonneg_right u hp.le]
  · rw [div_le_iff₀ hp]
    unfold deficit at a
    linarith only [a,mul_le_mul_of_nonneg_right g hp.le,hk,hl,
      mul_le_mul_of_nonneg_left hl h.le,
      mul_le_mul_of_nonneg_right hk (show 0 ≤ log k by linarith)]
  · change 0.495/((k:ℝ)-1) ≤ annealed k d
    rw [div_le_iff₀ hp]
    apply le_of_mul_le_mul_right _ h
    linarith only [mul_le_mul_of_nonneg_right z hp.le,hk]

theorem uniform_ordinary_window :
    ∀ᶠ k : ℕ in atTop, ∀ d, MiddleBand k d →
      Overlap.Window k d ∧ annealed k d ≤ 0.503/k := by
  have u := window_transfer 2 (fun _ _ _ => True)
    (fun k d _ => |k*annealed k d - deficit k d/2| ≤ 1/1000) (by
      intro α f r j _ hr hj _
      have l := (annealed_limit hr hj).abs
      rw [abs_zero] at l
      exact (l.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/1000))).mono fun _ e => e.le)
  filter_upwards [u,eventually_ge_atTop (1000:ℕ),(log_grows (show Tendsto (fun i : ℕ => i)
    atTop atTop from tendsto_id)).eventually (eventually_ge_atTop 1001)] with k w hk l
  intro d m
  refine ordinary_window (by exact_mod_cast hk) l m (w d 0 ?_ trivial)
  obtain ⟨a,b⟩ := abs_le.mp m
  unfold deficit at a b
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Response.Regular
