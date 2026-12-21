module

public import Response.Overlap.Wall
public import Response.Overlap.TailCost
@[expose] public section
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Overlap
variable {I : Type} [Fintype I] {x : I → ℝ} {k d u R : ℝ}

theorem Row.major (h : Row k x) (hk : 2 < k) (hd : 0 ≤ d)
    (hl : log (k-1) ≤ d/2/(k-1))
    (j : I) (hu : mass x (univ.erase j) = u) (hs : 0.495/(k-1) ≤ ordinary k d)
    (hR : R ≤ G k d x + 0.0001*u + 0.005/(k-1)) :
    R ≤ -0.49/(k-1) - debt x j (u/(k-1)) +
      u*(1-log ((k-1)*u)+2*u*log (k-1)+0.0001) := by
  have hm : 0 < k-1 := by linarith
  have hp : 0 ≤ u := by rw [← hu]; exact sum_nonneg fun _ _ => h.nn _
  have hh := h.entropy_peak hk j hu
  have hv := h.wall hk hd
  have hb : u ≤ 1 := by
    rw [← hu,← h.total]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => h.nn i
  have he := (mul_le_mul_of_nonneg_left (h.collision j hu)
    (show 0 ≤ d/2/(k-1) by positivity))
  have ha := mul_le_mul_of_nonneg_right hl (mul_nonneg (show 0 ≤ 2*u by positivity)
    (sub_nonneg.mpr hb))
  have hx : u*log (u/(k-1)) = u*log ((k-1)*u) - 2*u*log (k-1) := by
    rcases hp.eq_or_lt with hz|hu'
    · rw [← hz]; ring
    rw [log_div hu'.ne' hm.ne',log_mul hm.ne' hu'.ne']; ring
  have hc : -0.49/(k-1) = 0.005/(k-1)-0.495/(k-1) := by ring
  rw [hc]
  linarith
end Response.Overlap
