module

public import TrueFourCycleSignedPathExact
@[expose] public section

/-! Expand the two-edge coefficient after recentering at the actual edge
density. The disconnected opposite-edge term subtracts two row energies;
discarding it would give the wrong second-order polynomial. -/
namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity.SameM
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def signedRowEnergy (B : V → V → ℝ) : ℝ := ∑ a, (signedRows B a)^2
def signedEntryEnergy (B : V → V → ℝ) : ℝ := ∑ a,∑ b, (B a b)^2

omit [DecidableEq V] in
theorem signed_column_sum (B : V → V → ℝ) (hS : ∀ a b,B a b=B b a) (b : V) :
    (∑ a,B a b)=signedRows B b :=
  Finset.sum_congr rfl fun a _ => hS a b

theorem signed_adjacent_fold (B : V → V → ℝ) (h0 : ∀ a,B a a=0)
    (hS : ∀ a b,B a b=B b a) :
    cycleFold (markWedge B) = ((Fintype.card V:ℝ)-3)*
      (signedRowEnergy B-signedEntryEnergy B) := by
  unfold markWedge
  rw [cycleFold_forget4]
  congr 1
  have h (a b c : V) :
      (if distinctWedge a b c then B a b*B b c else 0) =
        B a b*B b c - (if a=c then (B b a)^2 else 0) := by
    by_cases hac : a=c
    · subst c
      rw [hS a b]
      simp [distinctWedge,pow_two]
    by_cases hab : a=b
    · subst b
      simp [distinctWedge,h0,hac]
    by_cases hbc : b=c
    · subst c
      simp [distinctWedge,h0,hac]
    simp [distinctWedge,hab,hac,hbc]
  simp_rw [h,Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  unfold signedRowEnergy signedEntryEnergy
  rw [Finset.sum_comm (f := fun a b => (B b a)^2)]
  congr 1
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum,←Finset.sum_mul,signed_column_sum B hS,signedRows,pow_two]

theorem signed_exclude_two (B : V → V → ℝ)
    (h0 : ∀ a,B a a=0) (hS : ∀ a b,B a b=B b a) (u x : V) (hux : u≠x) :
    (∑ v,∑ y,if (v≠u ∧ v≠x) ∧ (y≠u ∧ y≠x) then B v y else 0)=
      (∑ v,signedRows B v)-2*signedRows B u-2*signedRows B x+2*B u x := by
  have hp (v : V) :
      (∑ y,if (v≠u ∧ v≠x) ∧ (y≠u ∧ y≠x) then B v y else 0) =
      if v≠u ∧ v≠x then signedRows B v-B v u-B v x else 0 := by
    by_cases h : v ≠ u ∧ v ≠ x
    · simpa [h.1,h.2,signedRows] using sum_exclude_two (B v) u x hux
    · simp [h]
  simp_rw [hp,sum_exclude_two _ u x hux,Finset.sum_sub_distrib,signed_column_sum B hS]
  rw [h0 u,h0 x,hS x u]
  ring

omit [Fintype V] in
theorem signed_disjoint_local (B : V → V → ℝ) (h0 : ∀ a,B a a=0)
    (u x v y : V) (hux : u≠x) :
    (if distinctCycle u v x y then B u x*B v y else 0) =
      B u x*(if (v≠u ∧ v≠x) ∧ (y≠u ∧ y≠x) then B v y else 0) := by
  by_cases hvy : v=y
  · subst y
    simp [h0]
  have he : distinctCycle u v x y ↔ (v≠u ∧ v≠x) ∧ (y≠u ∧ y≠x) := by
    unfold distinctCycle
    have uv : u≠v ↔ v≠u := ⟨Ne.symm,Ne.symm⟩
    have uy : u≠y ↔ y≠u := ⟨Ne.symm,Ne.symm⟩
    have xy : x≠y ↔ y≠x := ⟨Ne.symm,Ne.symm⟩
    rw [uv,uy,xy]
    simp [hvy,hux,and_left_comm,and_assoc]
  by_cases h : (v≠u ∧ v≠x) ∧ (y≠u ∧ y≠x)
  · rw [ite_eq_left (he.mpr h),ite_eq_left h]
  · rw [ite_eq_right h,ite_eq_right (fun h' => h (he.mp h')),mul_zero]

theorem signed_opposite_fold (B : V → V → ℝ) (h0 : ∀ a,B a a=0)
    (hS : ∀ a b,B a b=B b a) (hTot : ∑ a,signedRows B a=0) :
    cycleFold (markOpp B) = -4*signedRowEnergy B+2*signedEntryEnergy B := by
  have hEq : cycleFold (markOpp B) =
    ∑ u,∑ x,B u x*(0-2*signedRows B u-2*signedRows B x+2*B u x) := by
    rw [←cycleFold_swap23 (markOpp B)]
    unfold cycleFold markOpp
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hux : u=x
    · subst x
      simp [h0]
    simp_rw [signed_disjoint_local B h0 u x _ _ hux,←Finset.mul_sum]
    rw [signed_exclude_two B h0 hS u x hux,hTot]
  rw [hEq]
  have hp (u x : V) : B u x*(0-2*signedRows B u-2*signedRows B x+2*B u x) =
      2*(B u x)^2-2*(B u x*signedRows B u)-2*(B u x*signedRows B x) := by ring
  have hu : (∑ u,∑ x,B u x*signedRows B u)=signedRowEnergy B := by
    unfold signedRowEnergy
    simp_rw [←Finset.sum_mul,signedRows,pow_two]
  have hx : (∑ u,∑ x,B u x*signedRows B x)=signedRowEnergy B := by
    rw [Finset.sum_comm]
    simp_rw [←Finset.sum_mul,signed_column_sum B hS,signedRowEnergy,pow_two]
  simp_rw [hp,Finset.sum_sub_distrib,←Finset.mul_sum]
  rw [hu,hx]
  unfold signedEntryEnergy
  ring

theorem signed_shift_pair_exact (B : V → V → ℝ) (h0 : ∀ a,B a a=0)
    (hS : ∀ a b,B a b=B b a) (hTot : ∑ a,signedRows B a=0) :
    2*signedShiftPair B = ((Fintype.card V:ℝ)-5)*signedRowEnergy B -
      ((Fintype.card V:ℝ)-4)*signedEntryEnergy B := by
  unfold signedShiftPair
  rw [signed_adjacent_fold B h0 hS,signed_opposite_fold B h0 hS hTot]
  ring

end
end JSP960.TrueFourCycle

