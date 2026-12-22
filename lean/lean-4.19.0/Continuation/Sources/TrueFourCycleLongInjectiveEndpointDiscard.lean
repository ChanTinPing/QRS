module

public import TrueFourCycleLongInjectiveEndpointWord
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open scoped BigOperators Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A finite mark union is charged without changing the endpoints.
Repeat and old-label sets may overlap; only the upper payment uses
their union bound. -/
theorem longInjective_endpoint_discard
    (K : Matrix I I ℝ) (hK : ∀ x y,0≤K x y) (m : ℕ) (x z : I)
    {J : Type*} [Fintype J] (tag : J→(Fin m→I)→Prop)
    (Clean : (Fin m→I)→Prop) (hCover : ∀ u,¬Clean u→∃ j,tag j u)
    (bill : J→ℝ)
    (hBill : ∀ j,(∑ u : Fin m→I,
      (if tag j u then longInjectiveEndpointWord K m x z u else 0))≤bill j) :
    (K^(m+1)) x z - ∑ u : Fin m→I, (if Clean u then longInjectiveEndpointWord K m x z u else 0)
      ≤∑ j,bill j := by
  classical
  rw [←longInjective_endpoint_word_sum,←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ u : Fin m→I, ∑ j, (if tag j u then longInjectiveEndpointWord K m x z u else 0) := by
      refine sum_le_sum fun u _=>?_
      have hNN (j : J) : 0≤(if tag j u then longInjectiveEndpointWord K m x z u else 0) := by
        split
        · exact longInjective_endpoint_word_nonneg K hK m x z u
        · exact le_rfl
      by_cases h : Clean u
      · simp only [h,ite_true,sub_self]
        exact sum_nonneg (fun j _=>hNN j)
      · obtain ⟨j,hj⟩ := hCover u h
        have H := single_le_sum (f := fun j : J=>
          if tag j u then longInjectiveEndpointWord K m x z u else 0)
          (fun j _=>hNN j) (Finset.mem_univ j)
        simpa only [h,hj,ite_false,ite_true,sub_zero] using H
    _ = ∑ j, ∑ u : Fin m→I, (if tag j u then longInjectiveEndpointWord K m x z u else 0) :=
      Finset.sum_comm
    _ ≤ _ := sum_le_sum (fun j _=>hBill j)

end
end JSP960.TrueFourCycle
