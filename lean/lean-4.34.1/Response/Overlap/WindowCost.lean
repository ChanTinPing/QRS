module

public import Response.Overlap.RowBound
public import Response.Overlap.HeadCost
public import Response.Overlap.HeadGain
public import Response.Overlap.ScalarBounds
public import Response.Overlap.Peak
@[expose] public section
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Overlap

structure Window (k d : ℝ) : Prop where
  size : 1000 ≤ k
  large : 128 ≤ log (k-1)
  low : log (k-1) ≤ d/2/(k-1)
  high : d/2/(k-1) ≤ 1.01*log (k-1)
  first : 0.495/(k-1) ≤ ordinary k d
variable {I : Type} [Fintype I] {x : I → ℝ} {k d u R : ℝ}

theorem Window.nn (h : Window k d) : 0 ≤ d := by
  have hm : 0 < k-1 := by linarith [h.size]
  have he := (le_div_iff₀ hm).mp h.low
  have hl : 0 < log (k-1) := by linarith [h.large]
  linarith [mul_pos hl hm]

theorem Window.price (h : Window k d) :
    Overlap.price k d ≤ 0.1*(12*log (k-1)) := by
  have hm : 0 < k-1 := by linarith [h.size]
  have hl : 0 < log (k-1) := by linarith [h.large]
  have hi : k/(k-1) ≤ 1.1 := (div_le_iff₀ hm).mpr (by linarith [h.size])
  have h0 : 0 < k := by linarith
  rw [show Overlap.price k d = d/2/(k-1)*(k/(k-1)) by unfold Overlap.price; field_simp]
  exact (mul_le_mul h.high hi (by positivity) (by positivity)).trans (by linarith)

theorem Window.flat (hw : Window k d) (h : Row k x) (hr : ∀ i, x i ≤ 0.001)
    (hR : R ≤ G k d x + 0.02*rel k x) : Flat k x R := by
  have hm : 0 < k-1 := by linarith [hw.size]
  obtain ⟨_,_,h1,h2⟩ := scalar_bounds hm rfl hw.large
  rw [sub_add_cancel] at h1 h2
  exact h.small (by linarith [hw.size]) hw.nn (by linarith [hw.large]) h1 h2 hr hw.price hR

theorem Window.peak (hw : Window k d) (h : Row k x) (j : I)
    (hu : mass x (univ.erase j) = u) (ht : 100*exp 2*u ≤ 0.05)
    (hR : R ≤ G k d x + 0.0001*u + 0.005/(k-1)) : Peak k x R j := by
  have hm : 0 < k-1 := by linarith [hw.size]
  obtain ⟨h1,h2,_,_⟩ := scalar_bounds hm rfl hw.large
  have hp : 0 ≤ u := by rw [← hu]; exact sum_nonneg fun _ _ => h.nn _
  have hv : u ≤ 0.1 := by linarith [mul_le_mul_of_nonneg_right (one_le_exp (by norm_num : (0:ℝ)≤2)) hp]
  have he : x j + u = 1 := by
    unfold mass at hu
    rw [← hu,add_sum_erase _ _ (mem_univ j),h.total]
  have hb := h.major (by linarith [hw.size]) hw.nn hw.low j hu hw.first hR
  apply Overlap.peak j h.nn (by linarith) hw.size zero_lt_one hu (by simpa using ht)
  rw [one_mul]
  split
  · rename_i hh
    have hx := high_gain hm hv hh.le hw.large h2 log16
    have hg : -0.49/(k-1) ≤ 0.52/(k-1) := by gcongr; norm_num
    linarith
  rename_i hh
  have hx := low_gain hm hp (le_of_not_gt hh) (by linarith [hw.large]) h1
  have hg : -0.49/(k-1)+1.01/(k-1) = 0.52/(k-1) := by ring
  linarith
end Response.Overlap
