module

public import ZigzagProfileExact
public import ZigzagProfileParameters
@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Tilt Residue FibreRepair.Witness
variable {n c k x : ℕ} {V : Block n} {P : Finset (Block n)}
variable {f : ℕ → ℕ} {y : ℝ} {upper : Bool}

theorem point_ratio (hc : 6000 ≤ c) (hk : 0 < k)
    (he : avg c y = removedGap (c+1) x k) (hu : avg c y ≤ 2.59) :
    1.84*(c:ℝ)*k ≤ 1.85*x := by
  have h : (c:ℝ) - 2.59 ≤ x/(k:ℝ) := by
    rw [he,removedGap,Nat.cast_succ] at hu
    linarith
  have hp : 0 < (k:ℝ) := by positivity
  rw [le_div_iff₀ hp] at h
  have hv : (6000:ℝ) ≤ c := by exact_mod_cast hc
  linarith only [h,mul_le_mul_of_nonneg_right hv hp.le,hp]

theorem top_points (hc : 6000 ≤ c) (hp : Parameters n (c+1) x (avg c y) upper)
    (hx : 1.84*(c:ℝ)*k ≤ 1.85*x)
    (hf : Shape (c+1) x k y f) (hm : ∀ i ∈ Ico 1 (c+1), multiplicity P i = f i) :
    (points (classes P c):ℝ) ≤ capShare upper * x := by
  have hpt : points (classes P c) = f c * c := by
    rw [← hm c (mem_Ico.mpr ⟨by omega,by omega⟩),points]
    refine (sum_congr rfl (g:=fun _ : Block n => c) (fun _ h => (mem_filter.mp h).2)).trans ?_
    rw [sum_const,Nat.nsmul_eq_mul]
    rfl
  rw [hpt,Nat.cast_mul]
  have he : (f c:ℝ) ≤ k*law c y 0 := hf.top.2
  have hh := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) c)
  have hv : 0 ≤ (k:ℝ)*c := by positivity
  cases upper
  · change _ ≤ (0.4:ℝ)*x
    linarith only [hh,hx,mul_le_mul_of_nonneg_left (low_atom hc hp.low) hv,
      Nat.cast_nonneg (α:=ℝ) x]
  change _ ≤ (0.16:ℝ)*x
  linarith only [hh,hx,mul_le_mul_of_nonneg_left (high_atom hc (hp.extra rfl)) hv,
    Nat.cast_nonneg (α:=ℝ) x]

#print axioms top_points
end Response.Zigzag.Replica.Profile
