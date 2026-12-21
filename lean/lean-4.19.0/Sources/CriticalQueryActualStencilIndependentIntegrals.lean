module

public import CriticalQueryActualStencilProduct
public import Mathlib.Logic.Equiv.Prod
@[expose] public section

namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample Poissonization
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {Y : I→Type*} [∀ i,Fintype (Y i)] [Fintype (∀ i,Y i)]

theorem independent_pieces_split_integral (P : ∀ i,FiniteLaw (Y i)) (b : I)
    (f : ((i : I)→Y i)→ℝ) :
    pathMean (independentPieceLaws P) f=
      pathMean (independentPieceLaws (fun j : {j // j≠b}=>P j.val))
        (fun rest=>pathMean (P b) (fun v=>f ((Equiv.piSplitAt b Y).symm (v,rest)))) := by
  classical
  let E := Equiv.piSplitAt b Y
  have hM (z : (i : I)→Y i) :
      (independentPieceLaws P).mass z=(P b).mass (z b)*
        (independentPieceLaws (fun j : {j // j≠b}=>P j.val)).mass (fun j=>z j.val) := by
    change (∏ i,(P i).mass (z i))=(P b).mass (z b)*(∏ j : {j // j≠b},(P j.val).mass (z j.val))
    rw [←mul_prod_erase (univ : Finset I) (fun i=>(P i).mass (z i)) (mem_univ b)]
    congr 1
    exact Finset.prod_subtype _ (by simp) _
  unfold pathMean
  calc
    _ = ∑ vr : Y b×((j : {j // j≠b})→Y j.val),
        ((P b).mass vr.1*(independentPieceLaws (fun j : {j // j≠b}=>P j.val)).mass vr.2)*
          f (E.symm vr) := by
      apply Fintype.sum_equiv E
      intro z
      rw [hM,E.symm_apply_apply]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type,sum_comm]
      apply sum_congr rfl
      intro x _
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      ring

theorem split_piece_fiber_upper (P : ∀ i,FiniteLaw (Y i)) (b : I)
    (f : ((i : I)→Y i)→ℝ) (C : ℝ)
    (h : ∀ rest,pathMean (P b) (fun v=>f ((Equiv.piSplitAt b Y).symm (v,rest)))≤C) :
    pathMean (independentPieceLaws P) f≤C := by
  rw [independent_pieces_split_integral P b f]
  let W := independentPieceLaws (fun j : {j // j≠b}=>P j.val)
  change (∑ rest,W.mass rest*_)≤C
  apply (sum_le_sum (fun rest _=>mul_le_mul_of_nonneg_left (h rest) (W.nonneg rest))).trans_eq
  rw [←sum_mul,W.total,one_mul]

theorem independent_pieces_one_coordinate_mean (P : ∀ i,FiniteLaw (Y i)) (b : I)
    (f : Y b→ℝ) :
    pathMean (independentPieceLaws P) (fun w=>f (w b))=pathMean (P b) f := by
  rw [independent_pieces_split_integral P b]
  let W := independentPieceLaws (fun j : {j // j≠b}=>P j.val)
  have he (rest : (j : {j // j≠b})→Y j.val) (v : Y b) :
      (Equiv.piSplitAt b Y).symm (v,rest) b=v := by simp [Equiv.piSplitAt]
  simp only [he]
  unfold pathMean
  rw [←sum_mul,FiniteLaw.total,one_mul]

#print axioms independent_pieces_split_integral
#print axioms independent_pieces_one_coordinate_mean
end
end JSP960.CriticalQuery.Predictable
