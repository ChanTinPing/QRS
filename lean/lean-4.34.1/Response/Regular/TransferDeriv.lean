module

public import Response.Regular.PairedJoint
public import Response.Regular.FirstCancellation
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ} {p : ℝ}

def rowShift (p : ℝ) (T : Labels C → Labels C → ℝ) (u b : Labels C) :=
  tensor (q p (Fintype.card C)) p u b * pairPort p b * (T u b - 1)

def transferRow (β : ℝ) (μ : Labels C → ℝ) (v : Labels C → Labels C → ℝ) (a : Labels C) :=
  ∑ u, μ u * ∑ b, v u b * transferPair β a u b

theorem transfer_deriv
    (fp : (1-Fintype.card C*p)*Z p (Fintype.card C) d = Y p (Fintype.card C) d)
    (hz : 0 < Z p (Fintype.card C) d) (hy : 0 < Y p (Fintype.card C) d)
    (hp : 1-p ≠ 0) (hq : q p (Fintype.card C) ≠ 0)
    (T : Labels C → Labels C → ℝ) (a : Labels C) :
    deriv (starPath (centres (d:=d)) wordPorts (pairedLaw p) T a) 0 =
      (d+1:ℕ) * transferRow (switchRate p (Fintype.card C) d) (pairPort p) (rowShift p T) a /
        fiber (centres (d:=d)) (pairedLaw p) a := by
  let w := fun x : TwoWords C d => if centres x = a then pairedLaw p x else 0
  have h (i : Fin (d+1)) :
      (∑ x, w x * (T (wordPorts x i).1 (wordPorts x i).2 - 1)) =
      transferRow (switchRate p (Fintype.card C) d) (pairPort p) (rowShift p T) a := by
    refine (integrate_fiber (fun x => wordPorts x i) w (fun z => T z.1 z.2 - 1)).trans ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold w rowShift
    rw [paired_joint fp hz hy hp hq]
    ring
  rw [(star_derivative _ _ _ _ _).deriv,linearPart]
  congr 1
  unfold fiber
  have m (x : TwoWords C d) (y : ℝ) :
      (if centres x = a then pairedLaw p x * y else 0) = w x * y := by simp [w,ite_mul]
  simp only [m]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end Response.Regular
