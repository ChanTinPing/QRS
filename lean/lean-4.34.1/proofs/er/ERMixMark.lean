module

public import ERMixStarGrowth
public import Response.ER.Transversal
public import Response.ERLower.QRSColourHighWitness
public import Response.ER.Slope
@[expose] public section

/-! An additive mark on a Poisson product. No division by a
one-input weight is needed, including when that weight is zero. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical
open Response.ER.Reverse (avg_sub avg_right)
variable {k : ℕ} (G : Chart.Grid k) (d : ℝ) (f h : G.D × G.X → ℝ)

def marks (s : Sample G) := ∑ i, h (s.2 i)

theorem ok_marks : OK G (marks G h) := by
  refine OK.mono (OK.prod G (fun z => 1 + |h z|)) fun s => ?_
  unfold marks product
  refine (abs_sum_le_sum_abs _ _).trans ?_
  induction (univ : Finset (Fin s.1)) using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    rw [sum_insert hi,prod_insert hi,add_mul,one_mul]
    have e := one_le_prod₀ (s := u) (f := fun j => 1 + |h (s.2 j)|)
      (fun j _ => le_add_of_nonneg_right (abs_nonneg _))
    exact (add_le_add (le_mul_of_one_le_right (abs_nonneg _) e) ih).trans_eq (add_comm _ _)

theorem E_mark :
    E G d (fun s => product G f s * marks G h s) =
      d * avg G.joint (fun z => f z * h z) * Real.exp (d * (avg G.joint f - 1)) := by
  apply HasSum.tsum_eq
  rw [←hasSum_nat_add_iff' 1]
  simp only [sum_range_one,marks,Finset.univ_eq_empty,Finset.sum_empty,mul_zero,avg_const,sub_zero]
  apply ((poisson_pgf d (avg G.joint f)).mul_left
    (d * avg G.joint (fun z => f z * h z))).congr_fun
  intro n
  have aux (i : Fin (n+1)) :
      avg (iid G.joint (Fin (n+1))) (fun x => product G f ⟨n+1,x⟩ * h (x i)) =
        avg G.joint (fun z => f z * h z) * avg G.joint f ^ n := by
    refine Eq.trans ?_ (iid_mark_expect G.joint (fun z => f z * h z) f i)
    apply congrArg (avg _)
    funext x
    change (∏ j, f (x j)) * h (x i) = _
    rw [←mul_prod_erase univ _ (mem_univ i)]
    ring
  change poissonMass d (n+1) * avg (iid G.joint (Fin (n+1))) (fun y =>
    product G f ⟨n+1,y⟩ * ∑ i : Fin (n+1), h (y i)) = _
  simp only [mul_sum,Probe.avg_sum,aux,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  rw [←mul_assoc,poisson_shift]
  ring

#print axioms E_mark
end Response.ERLower.Mixed
