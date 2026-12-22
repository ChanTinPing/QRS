module

public import TrueFourCycleEffectiveDuplicateClockProduct
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def effectiveDuplicateWeightOnWalk {k : ℕ} (A B : ℝ→Matrix I I ℝ)
    (x y : Fin k→ℝ) (u : I) (z : Fin k→I) (i : Fin k) : ℝ :=
  effectiveWalkStep A u z i (x i) *
    B (y i) (z i) ((Fin.cons (α := fun _ : Fin (k+1)=>I) u z) i.castSucc)

theorem effective_duplicate_product_walk_expansion
    (A B : ℝ→Matrix I I ℝ)
    (k : ℕ) (x y : Fin k→ℝ) (u v : I) :
    effectiveDuplicatePathProduct A B k x y u v =
      ∑ z : Fin k→I,if effectiveWalkTarget u z=v then
        ∏ i,effectiveDuplicateWeightOnWalk A B x y u z i else 0 := by
  classical
  induction k generalizing u with
  | zero =>
    simp [effectiveDuplicatePathProduct,effectiveWalkTarget,Matrix.one_apply]
  | succ k ih =>
    rw [effectiveDuplicatePathProduct,Matrix.mul_apply]
    let wage := fun z : Fin (k+1)→I=>if effectiveWalkTarget u z=v then
      ∏ i,effectiveDuplicateWeightOnWalk A B x y u z i else 0
    have hChart : (∑ z : Fin (k+1)→I,wage z)=∑ w : I,∑ z : Fin k→I,wage (Fin.cons w z) := by
      calc
        _ = ∑ pair : I × (Fin k→I), wage (Fin.cons pair.1 pair.2) :=
          ((Fin.consEquiv (fun _ : Fin (k+1)=>I)).sum_comp wage).symm
        _ = _ := Fintype.sum_prod_type (fun pair : I × (Fin k→I)=>wage (Fin.cons pair.1 pair.2))
    change _=(∑ z,wage z)
    rw [hChart]
    apply sum_congr rfl
    intro w _
    rw [ih (fun i=>x i.succ) (fun i=>y i.succ),Finset.mul_sum]
    apply sum_congr rfl
    intro z _
    unfold wage
    rw [effective_target_cons]
    by_cases hz : effectiveWalkTarget w z=v
    · rw [ite_eq_left hz,ite_eq_left hz,Fin.prod_univ_succ]
      rfl
    · simp [hz]

theorem effective_overlap_reflected_position {p k q : ℕ} (j : Fin k) :
    let left : Fin (p+k+q) := ⟨p+j.val,by omega⟩
    let right : Fin (p+k+q) := ⟨q+j.rev.val,by have:=j.rev.isLt; omega⟩
    right.rev=left := by
  dsimp only
  apply Fin.ext
  rw [Fin.val_rev]
  have he := Fin.val_rev j
  change (p+k+q)-(q+j.rev.val+1)=p+j.val
  omega

#print axioms effective_duplicate_product_walk_expansion
#print axioms effective_overlap_reflected_position
end
end JSP960.TrueFourCycle
