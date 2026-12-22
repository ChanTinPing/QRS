module

public import TrueFourCycleRestoreMissingSlot
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators Classical
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def restoreKillMask (K : Finset I) (v : I→ℝ) (i : I) : ℝ := if i∈K then 0 else v i

omit [Fintype I] in
theorem restore_killed_mon_prod (K J : Finset I) (v : I→ℝ) :
    (∏ i∈J,restoreKillMask K v i)=if (J∩K).Nonempty then 0 else (∏ i∈J,v i) := by
  by_cases h : (J∩K).Nonempty
  · obtain ⟨i,hi⟩ := h
    have hJ := (mem_inter.mp hi).1
    have hK := (mem_inter.mp hi).2
    rw [ite_eq_left ⟨i,hi⟩]
    exact prod_eq_zero hJ (by simp [restoreKillMask,hK])
  · rw [ite_eq_right h]
    apply prod_congr rfl
    intro i hi
    have hK : i∉K := fun hm=>h ⟨i,mem_inter.mpr ⟨hi,hm⟩⟩
    exact ite_eq_right hK

/-- A killed pair's signed restoration difference has no constant
    monomial and no term missing a changed slot. The exact sign of every
    term is retained before applying a positive product upper. -/
theorem restore_centered_killed_monomials (K : Finset I) (q : ℝ) (v : I→ℝ) :
    (∏ i,(restoreKillMask K v i-q))-(∏ i,(v i-q)) =
    -∑ J : Finset I,if (J∩K).Nonempty then (-q)^Jᶜ.card*(∏ i∈J,v i) else 0 := by
  simp only [sub_eq_add_neg]
  rw [Fintype.prod_add (restoreKillMask K v) (fun _=>-q),Fintype.prod_add v (fun _=>-q)]
  rw [←sum_neg_distrib,←sum_add_distrib,←sum_neg_distrib]
  apply sum_congr rfl
  intro J _
  rw [restore_killed_mon_prod]
  simp only [prod_const]
  by_cases h : (J∩K).Nonempty <;> simp only [h,ite_true,ite_false,zero_mul] <;> ring

/-- A set of lifetime threshold tests combines by resourcewise max.
    The theorem is valid on the same physical or private array. -/
theorem restore_merged_thresholds {U : Type*} (life a b : U→ℝ) :
    (∀ i,a i < life i) ∧ (∀ i,b i < life i) ↔ ∀ i,max (a i) (b i)<life i := by
  constructor
  · rintro ⟨ha,hb⟩ i
    exact max_lt_iff.mpr ⟨ha i,hb i⟩
  · intro h
    exact ⟨fun i=>(max_lt_iff.mp (h i)).1,fun i=>(max_lt_iff.mp (h i)).2⟩

end
end JSP960.TrueFourCycle
