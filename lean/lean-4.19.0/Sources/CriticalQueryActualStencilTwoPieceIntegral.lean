module

public import CriticalQueryActualStencilIndependentIntegrals
@[expose] public section

namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {Y : I→Type*} [∀ i,Fintype (Y i)] [Fintype (∀ i,Y i)]

/-- First integrate one exclusive mark; only after that may the
second isolated mark be shared by both factors. -/
theorem independent_piece_exclusive_product_bound (P : ∀ i,FiniteLaw (Y i)) (b : I)
    (f g : ((i : I)→Y i)→ℝ) (q : ((i : {i // i≠b})→Y i.val)→ℝ)
    (C : ℝ) (hq : ∀ r,0≤q r)
    (hg : ∀ r z,g ((Equiv.piSplitAt b Y).symm (z,r))=q r)
    (hf : ∀ r,pathMean (P b) (fun v=>f ((Equiv.piSplitAt b Y).symm (v,r)))≤C) :
    pathMean (independentPieceLaws P) (fun w=>f w*g w)≤
      C*pathMean (independentPieceLaws P) g := by
  rw [independent_pieces_split_integral P b (fun w=>f w*g w),
    independent_pieces_split_integral P b g]
  let R := independentPieceLaws (fun i : {i // i≠b}=>P i.val)
  have hS (r : (i : {i // i≠b})→Y i.val) :
      pathMean (P b) (fun v=>f ((Equiv.piSplitAt b Y).symm (v,r))*q r)≤C*q r := by
    have hh := mul_le_mul_of_nonneg_right (hf r) (hq r)
    unfold pathMean at *
    simpa only [sum_mul,mul_assoc] using hh
  simp only [hg]
  change (∑ r, R.mass r*pathMean (P b) (fun v=>f ((Equiv.piSplitAt b Y).symm (v,r))*q r))≤_
  let Y0 := P b
  have he (r : (i : {i // i≠b})→Y i.val) : pathMean Y0 (fun _=>q r)=q r := by
    unfold pathMean
    rw [←sum_mul,Y0.total,one_mul]
  change (∑ r,R.mass r*_)≤C*(∑ r,R.mass r*pathMean Y0 (fun _=>q r))
  rw [mul_sum]
  apply sum_le_sum
  intro r _
  rw [he]
  exact (mul_le_mul_of_nonneg_left (hS r) (R.nonneg r)).trans_eq (by ring)

#print axioms independent_piece_exclusive_product_bound
end
end JSP960.CriticalQuery.Predictable
