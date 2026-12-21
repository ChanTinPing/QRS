module

public import CriticalQueryActualTotalSquare
public import CriticalQueryActualSignedTally
public import CriticalQueryTruePopDiffusion
@[expose] public section

/-!
# Processed codegree correction at the physical current parent
The finite potential bounds the centered column over true processed
labels. The predictable current parent may be chosen adaptively only
after the signed tests for every deterministic host label are covered.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {K : ℕ}
variable (C : TrueChronology G univ S K)

omit [Nonempty V] in
theorem actual_raw_old_as_codegrees (x0 : V) (i : ℕ) (hi : i∈C.popIndices) :
    (ordinaryRawCode C x0 i:ℝ) =
       ∑ y∈(C.state i).processed,codegreeOff G y (C.parent x0 i) := by
  let x := C.parent x0 i
  have hiK := mem_range.mp (mem_filter.mp hi).1
  have hX : x∉(C.state i).processed := fun h=>
    disjoint_left.mp (C.invariant (subset_univ _) i hiK.le).2.2.2.1
      (List.mem_toFinset.mpr (C.parent_live x0 i hi)) h
  unfold ordinaryRawCode
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro y hy
  have hne : y≠x := fun h=>hX (h ▸ hy)
  simp [codegreeOff,hne,neighbors,x]

theorem true_actual_nominal_old_column
    (x0 : V) (i : ℕ) (hi : i∈C.popIndices) (p : ℝ) (φ : V→ℝ)
    (D δ η : ℝ) (hD : 0≤D) (hδ : 0≤δ) (hδ1 : δ≤1) (hη : 0≤η) (hη1 : η≤1/2)
    (hDiag : ∀ x, |degreeReal G x-D|≤δ*D) (hPerron : ∀ x,|φ x-1|≤η)
    (s : ℕ) (E Q R J : ℝ)
    (hE : ∀ y,|∑ j∈range i,C.tallyPotentialError x0 p (codegreeResidual G φ y) s j|≤E)
    (hQ : ∀ y,|queueWeight (finitePotential G p (codegreeResidual G φ y) s) (C.state 0)-
            queueWeight (finitePotential G p (codegreeResidual G φ y) s) (C.state i)|≤Q)
    (hR : ∀ y,|∑ j∈range i,C.tallyResid x0 p (codegreeResidual G φ y) s j|≤R)
    (hJ : ∀ y,|∑ j∈range i,C.tallyRootInjection p (codegreeResidual G φ y) s j|≤J) :
    |(ordinaryRawCode C x0 i:ℝ)-(D^2/(Fintype.card V:ℝ))*((C.state i).processed.card:ℝ)|≤
      Q+E+R+J+
      ((24*η*(D^2+3*δ*D^2+2*D)+(3*δ*D^2+2*D))/(Fintype.card V:ℝ))*((C.state i).processed.card:ℝ) := by
  let y := C.parent x0 i
  let U := (C.state i).processed
  let c := D^2/(Fintype.card V:ℝ)
  let m := (24*η*(D^2+3*δ*D^2+2*D)+(3*δ*D^2+2*D))/(Fintype.card V:ℝ)
  let f := codegreeResidual G φ y
  have hiK := mem_range.mp (mem_filter.mp hi).1
  have hS := C.signed_processed_codegree_from_actual_budget (subset_univ _) x0 p f s i hiK.le
    E Q R J (hE y) (hQ y) (hR y) (hJ y)
  rw [actual_raw_old_as_codegrees C x0 i hi]
  change |(∑ x∈U,codegreeOff G x y)-c*(U.card:ℝ)|≤Q+E+R+J+m*(U.card:ℝ)
  have hf (x : V) : |codegreeOff G x y-f x-c|≤m := by
    unfold f codegreeResidual
    rw [sub_sub_cancel]
    exact codegree_perron_close_nominal G φ y D δ η hD hδ hδ1 hη hη1 hDiag hPerron x
  have hEq : (∑ x∈U,codegreeOff G x y)-c*(U.card:ℝ) =
      (∑ x∈U,f x)+∑ x∈U,(codegreeOff G x y-f x-c) := by
    simp only [sum_sub_distrib,sum_const,nsmul_eq_mul]
    ring
  rw [hEq]
  apply (abs_add_le _ _).trans
  apply add_le_add hS
  apply (abs_sum_le_sum_abs _ _).trans
  exact (sum_le_sum (fun x _=>hf x)).trans_eq (by simp [nsmul_eq_mul,mul_comm])

#print axioms true_actual_nominal_old_column
end
end JSP960.CriticalQuery.FixedSample
