module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkEndpointWeight
public import TrueFourCycleIndependentOffNativeTrueLongRootForkCollisionPay
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix
open scoped Classical BigOperators
noncomputable section

/-- The prescribed final s is outside these j+1 coordinates;
all other coincidences, including a return to the start, are paid. -/
theorem off_long_root_endpoint_repeat_union
    {I : Type*} [Fintype I] (j : ℕ) (s : I) (W : (Fin j→I)→ℝ)
    (hW : ∀ w,0≤W w) (C : ℝ) (hC : 0≤C)
    (hPair : ∀ b c : Fin (j+1),b<c →
      (∑ w∈univ.filter (fun w : Fin j→I => Fin.cons (α := fun _ : Fin (j+1) => I) s w b=Fin.cons (α := fun _ : Fin (j+1) => I) s w c),W w)≤C) :
    (∑ w∈univ.filter (fun w : Fin j→I => ¬Function.Injective (Fin.cons (α := fun _ : Fin (j+1) => I) s w)),W w)≤
      ((j+1:ℕ):ℝ)^2*C := by
  let Q : Finset (Fin (j+1)×Fin (j+1)) := univ.filter (fun q=>q.1<q.2)
  let K (q : Fin (j+1)×Fin (j+1)) (w : Fin j→I) :=
    if Fin.cons (α := fun _ : Fin (j+1) => I) s w q.1=Fin.cons (α := fun _ : Fin (j+1) => I) s w q.2 then W w else 0
  rw [Finset.sum_filter]
  calc
    _ ≤ ∑ w : Fin j→I,∑ q∈Q,K q w := by
      apply Finset.sum_le_sum
      intro w _
      by_cases h : Function.Injective (Fin.cons (α := fun _ : Fin (j+1) => I) s w)
      · rw [ite_eq_right ((fun nh=>nh h))]
        apply Finset.sum_nonneg
        intro q _
        unfold K
        split <;> first | exact hW w | exact le_rfl
      · rw [ite_eq_left h]
        classical
        unfold Function.Injective at h
        push Not at h
        obtain ⟨b,c,hEq,hne⟩ := h
        have pick : ∃ q∈Q,Fin.cons (α := fun _ : Fin (j+1) => I) s w q.1=Fin.cons (α := fun _ : Fin (j+1) => I) s w q.2 := by
          rcases lt_or_gt_of_ne hne with hlt|hgt
          · exact ⟨(b,c),mem_filter.mpr ⟨mem_univ _,hlt⟩,hEq⟩
          · exact ⟨(c,b),mem_filter.mpr ⟨mem_univ _,hgt⟩,hEq.symm⟩
        obtain ⟨q,hq,hqw⟩ := pick
        have h1 : W w=K q w := by simp [K,hqw]
        rw [h1]
        apply Finset.single_le_sum _ hq
        intro p _
        unfold K
        split <;> first | exact hW w | exact le_rfl
    _ = ∑ q∈Q,∑ w : Fin j→I,K q w := Finset.sum_comm
    _ ≤ ∑ _q∈Q,C := by
      apply Finset.sum_le_sum
      intro q hq
      simpa only [K,Finset.sum_filter] using hPair q.1 q.2 (mem_filter.mp hq).2
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hC
      have hCard : Q.card≤(j+1)^2 :=
        (card_filter_le _ _).trans_eq (by simp [pow_two])
      exact_mod_cast hCard

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
