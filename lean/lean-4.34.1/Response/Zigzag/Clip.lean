module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag
def clip (z h x : ℝ) := min (h+1) (max (x-z) 0)

theorem clip_mono {z h x y : ℝ} (hxy : x ≤ y) : clip z h x ≤ clip z h y :=
  min_le_min le_rfl (max_le_max (by linarith) le_rfl)

theorem clip_gain {z h x y : ℝ} (hx : x ∈ Set.Icc z (z+h)) (hxy : x ≤ y) :
    min 1 (y-x) ≤ clip z h y - clip z h x := by
  obtain ⟨hl,hr⟩ := hx
  unfold clip
  rw [max_eq_left (by linarith : 0 ≤ x-z),max_eq_left (by linarith : 0 ≤ y-z),
    min_eq_right (by linarith : x-z ≤ h+1)]
  exact le_sub_iff_add_le.mpr (le_min
    (by linarith [min_le_left (1:ℝ) (y-x)]) (by linarith [min_le_right (1:ℝ) (y-x)]))

variable {Ω L : Type} [Fintype Ω] [Fintype L]

def hits (X : Ω → ℝ) (A : Finset Ω) (z h : ℝ) :=
  A.filter fun x => X x ∈ Set.Icc z (z+h)

theorem clipped_drift (X : Ω → ℝ) (plant : Ω → L → Ω)
    (A : Finset Ω) {d : ℝ}
    (hm : ∀ x i, X x ≤ X (plant x i))
    (hd : ∀ x ∈ A, d ≤ ∑ i, min 1 (X (plant x i)-X x)) (z h : ℝ) :
    (hits X A z h).card * d ≤
      ∑ x, ∑ i, (clip z h (X (plant x i)) - clip z h (X x)) := by
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
    (subset_univ (hits X A z h)) fun x _ _ =>
      sum_nonneg fun i _ => sub_nonneg.mpr (clip_mono (hm x i)))
  intro x hx
  obtain ⟨ha,he⟩ := mem_filter.mp hx
  exact (hd x ha).trans (sum_le_sum fun i _ => clip_gain he (hm x i))
end Response.Zigzag
