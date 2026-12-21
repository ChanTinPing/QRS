module

public import ZigzagPosMomSquareWindow
@[expose] public section

/-! Upper truncation on the common event. Clipping at the cap
rather than deleting the whole term also gives the same bound. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
variable {x b k f : ℕ} {P : Finset (Block x)} {r z κ : ℝ}

def cutoff (x b k : ℕ) (z κ : ℝ) :=
  exp (-(topPoissonMean x k b)/2-z*scale x b k+κ*scale x b k)

def clip (b k f : ℕ) (P : Finset (Block x)) (z κ r : ℝ) (G : Graph x) :=
  min (gated b r (mix b k P (rawTilt x f)) G) (cutoff x b k z κ)

theorem clip_bounds (hb : 0 < b) (k f : ℕ) (P : Finset (Block x)) (z κ r : ℝ) (G : Graph x) :
    0 ≤ clip b k f P z κ r G ∧ clip b k f P z κ r G ≤ cutoff x b k z κ ∧
      clip b k f P z κ r G ≤ gated b r (mix b k P (rawTilt x f)) G ∧
      clip b k f P z κ r G ≤ integratedHighWeight (b:=b) (k:=k) P (rawTilt x f) G := by
  have e := mix_bounds hb k P (rawTilt x f) G
  have s : step r (Y b G) ∈ Set.Icc (0:ℝ) 1 := by unfold step;split <;> simp
  exact ⟨le_min (mul_nonneg e.1 s.1) (exp_pos _).le,min_le_right ..,min_le_left ..,
    (min_le_left ..).trans ((mul_le_of_le_one_right e.1 s.2).trans e.2)⟩

theorem undo_ge (hk : 0 < k) (hx : b ≤ x) (m : 0 < expected x b) (G : Graph x)
    (g : z ≤ Y b G) : exp (z*scale x b k) ≤ undo b k G := by
  have t := (le_div_iff₀ (Real.sqrt_pos.mpr m)).mp g
  rw [← tilt_sqrt hk hx]
  unfold undo
  apply exp_le_exp.mpr
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left t (tilt_nn ..)

theorem clip_loss (hb : 0 < b) (hk : 0 < k) (hx : b ≤ x) (m : 0 < expected x b)
    (f : ℕ) (P : Finset (Block x)) (zr : z ≤ r) (κ : ℝ) (G : Graph x) :
    let w := mix b k P (rawTilt x f)
    gated b r w G ≤ clip b k f P z κ r G +
      exp (topPoissonMean x k b/2-κ*scale x b k)*((w G)^2*undo b k G) := by
  intro w
  let C := cutoff x b k z κ
  let H := exp (topPoissonMean x k b/2-κ*scale x b k)
  have h : 0 ≤ H := (exp_pos _).le
  have up : 0 ≤ H*((w G)^2*undo b k G) := mul_nonneg h (mul_nonneg (sq_nonneg _) (exp_pos _).le)
  by_cases d : gated b r w G ≤ C
  · exact (le_of_eq (min_eq_left d).symm).trans (le_add_of_nonneg_right up)
  have e : r ≤ Y b G := by
    by_contra a
    apply d
    rw [gated,step,ite_eq_right a,mul_zero]
    exact (exp_pos _).le
  have c := (clip_bounds hb k f P z κ r G).1
  refine le_trans ?_ (le_add_of_nonneg_left c)
  rw [gated,step,ite_eq_left e,mul_one] at d ⊢
  have l : 1 ≤ H*(w G*undo b k G) := by
    have pos : 0 ≤ C := (exp_pos _).le
    have p := mul_le_mul (not_le.mp d).le (undo_ge hk hx m G (zr.trans e))
      (exp_pos _).le (pos.trans (not_le.mp d).le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left p h)
    unfold H C cutoff
    rw [← exp_add,← exp_add,show topPoissonMean x k b/2-κ*scale x b k+
      (-(topPoissonMean x k b)/2-z*scale x b k+κ*scale x b k+z*scale x b k) = 0 by ring,exp_zero]
  have v := le_mul_of_one_le_right (mix_bounds hb k P (rawTilt x f) G).1 l
  exact v.trans_eq (by unfold w H; ring)

#print axioms clip_loss
end CountGate

end Response.Zigzag.Replica.FibreRepair
