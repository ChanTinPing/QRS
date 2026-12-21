module

public import TrueFourCycleEffectiveOccupiedRepeatClosedUnion
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open scoped BigOperators
noncomputable section
variable {I X : Type*} [Fintype I] [DecidableEq I]

theorem effective_list_scalar_matrix_product (ρ : X→ℝ) (M : X→Matrix I I ℝ) (xs : List X) :
    (xs.map (fun x=>ρ x • M x)).prod=(xs.map ρ).prod • (xs.map M).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.prod_cons,ih,Matrix.smul_mul,Matrix.mul_smul,MulAction.mul_smul]
    exact smul_comm _ _ _

theorem effective_repeat_pair_weight_scale (ρ : X→ℝ) (M : X→Matrix I I ℝ)
    (xs : List X) (c : X) (i j : ℕ) (hij : i+j≤xs.length) :
    (∑ u,∑ v,∑ z,(ρ c • M c) v u*
      effectiveWalkRepeatPair (xs.map (fun x=>ρ x • M x)) i j z u v) =
      ((xs.map ρ).prod*ρ c)*(∑ u,∑ v,∑ z,M c v u*effectiveWalkRepeatPair (xs.map M) i j z u v) := by
  have hi₁ : i+j≤(xs.map M).length := by simpa only [List.length_map] using hij
  have hi₂ : i+j≤(xs.map (fun x=>ρ x • M x)).length := by simpa only [List.length_map] using hij
  simp_rw [effective_walk_repeat_pair_factor _ _ _ hi₁,effective_walk_repeat_pair_factor _ _ _ hi₂,
    ←List.map_drop,←List.map_take,effective_ordered_walk_entry_eq_product,effective_list_scalar_matrix_product,
    Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  have hParts : ((xs.take i).map ρ).prod*(((xs.drop i).take j).map ρ).prod*
      (((xs.drop i).drop j).map ρ).prod=(xs.map ρ).prod := by
    rw [←List.prod_append,←List.prod_append,←List.map_append,←List.map_append,
      List.append_assoc,List.take_append_drop,List.take_append_drop]
  refine Finset.sum_congr rfl (fun u _=>Finset.sum_congr rfl (fun v _=>Finset.sum_congr rfl (fun z _=>?_)))
  rw [←hParts]
  ring

#print axioms effective_repeat_pair_weight_scale
end
end JSP960.TrueFourCycle

