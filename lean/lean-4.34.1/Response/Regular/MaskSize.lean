module

public import Response.Regular.CentreBounds
public import Response.Regular.Preimage
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

variable {C : Type*} [Fintype C]

def maskSize (z : ℝ) (V : Labels C → ℝ) (a : Labels C) :=
  V a + V (none,a.2) + V (a.1,none) + z*V (none,none)

theorem masked_weight {k z : ℝ} (hk : 1 ≤ k) (hz : z^2*k ≤ 1)
    (w V : Labels C → ℝ) (hv : ∀ a, 0 ≤ V a) (zn : 0 ≤ z)
    (hw : ∀ a, 0 ≤ w a) (small : ∀ a, 1/(32*k^2) ≤ w a)
    (mass : ∑ a, w a ≤ 2)
    (row : ∀ i, (∑ j, w (i,j)) ≤ 8/k)
    (col : ∀ j, (∑ i, w (i,j)) ≤ 8/k) :
    (∑ a, w a*(maskSize z V a)^2) ≤ 2400*k*(∑ a, w a*(V a)^2) := by
  have p : 0 < k := by linarith
  have single (a) : 8/k ≤ 256*k*w a := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (small a) (by positivity : 0 ≤ 256*k))
    exact le_of_eq (by field_simp; ring)
  have double : 2 ≤ 64*k^2*w (none,none) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (small (none,none)) (by positivity : 0 ≤ 64*k^2))
    exact le_of_eq (by field_simp; ring)
  let s := ∑ a, w a*(V a)^2
  have n : 0 ≤ s := Finset.sum_nonneg fun a _ => mul_nonneg (hw _) (sq_nonneg _)
  have l : (∑ a : Labels C, w a*(V (none,a.2))^2) ≤ 256*k*s := by
    unfold s
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    exact replace_one (fun i j => w (i,j)) (fun i j => w (i,j)) (fun i j => V (i,j))
      none (by positivity) (fun _ _ => hw _) (fun j => (col j).trans (single _))
  have r : (∑ a : Labels C, w a*(V (a.1,none))^2) ≤ 256*k*s := by
    unfold s
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact replace_one (fun i j => w (j,i)) (fun i j => w (j,i)) (fun i j => V (j,i))
      none (by positivity) (fun _ _ => hw _) (fun i => (row i).trans (single _))
  have both := replace_both w w V (none,none) (by positivity : 0 ≤ 64*k^2) hw (mass.trans double)
  have g := four_moments w (maskSize z V) V (fun a => V (none,a.2))
    (fun a => V (a.1,none)) (fun _ => V (none,none)) 1 1 z hw
  have u : ∀ a, |maskSize z V a| ≤ 1*V a + 1*V (none,a.2) + 1*V (a.1,none) + z*V (none,none) := by
    intro a
    have h := hv a
    have h' := hv (none,a.2)
    have h'' := hv (a.1,none)
    have h''' := hv (none,none)
    simp only [maskSize,one_mul,abs_of_nonneg (show 0 ≤ V a+V (none,a.2)+V (a.1,none)+z*V (none,none) by positivity)]
    exact le_rfl
  refine (g u).trans ?_
  change 4*(1^2*s + _ + _ + _) ≤ 2400*k*s
  have v := mul_le_mul_of_nonneg_left both (sq_nonneg z)
  change _ ≤ z^2*(64*k^2*s) at v
  linarith only [l,r,v,mul_le_mul_of_nonneg_right hz (mul_nonneg p.le n),
    mul_le_mul_of_nonneg_right hk n,n]

end Response.Regular
