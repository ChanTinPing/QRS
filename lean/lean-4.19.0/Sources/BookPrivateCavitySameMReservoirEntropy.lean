module

public import BookPrivateCavitySameMReservoirCutGeometry
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

theorem powerset_size_gen (F : Finset V) (r : ℝ) :
    (∑ S∈F.powerset,r^S.card)=(1+r)^F.card := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert v F hv ih =>
      rw [Finset.sum_powerset_insert hv,Finset.card_insert_of_not_mem hv,pow_succ,ih]
      have hp (S : Finset V) (hS : S∈F.powerset) :
          r^(insert v S).card=r^S.card*r := by
        have h : v∉S := fun h => hv ((Finset.mem_powerset.mp hS) h)
        rw [Finset.card_insert_of_not_mem h,pow_succ]
      rw [Finset.sum_congr rfl hp,←Finset.sum_mul,ih]
      ring

variable [Fintype V]

theorem all_subsets_size_gen (r : ℝ) :
    (∑ S : Finset V,r^S.card)=(1+r)^Fintype.card V := by
  have he : (Finset.univ : Finset (Finset V))=(Finset.univ : Finset V).powerset := by
    ext S
    simp [Finset.mem_powerset]
  rw [he,powerset_size_gen,Finset.card_univ]

theorem complemented_subsets_size_gen (r : ℝ) :
    (∑ S : Finset V,r^(Fintype.card V-S.card))=(1+r)^Fintype.card V := by
  let e : Finset V ≃ Finset V := (show Function.Involutive (fun S : Finset V => Sᶜ) from fun S => compl_compl S).toPerm _
  have h : (∑ S : Finset V,r^(Fintype.card V-S.card))=∑ S : Finset V,r^S.card := by
    apply Fintype.sum_equiv e
    intro S
    change r^(Fintype.card V-S.card)=r^(Sᶜ).card
    rw [Finset.card_compl]
  rw [h,all_subsets_size_gen]

theorem hamming_center_bound (T : Finset V) (r : ℝ) (hr : 0≤r) :
    (∑ S : Finset V,r^(hammingSide S T))≤2*(1+r)^Fintype.card V := by
  let e : Finset V ≃ Finset V :=
    (show Function.Involutive (fun S : Finset V => symmDiff S T) from by
      intro S
      simp [symmDiff_assoc]).toPerm _
  let f (S : Finset V) := r^(min S.card (Fintype.card V-S.card))
  have h : (∑ S : Finset V,r^(hammingSide S T))=∑ S,f S := e.sum_comp f
  rw [h]
  calc
    _ ≤ ∑ S : Finset V,(r^S.card+r^(Fintype.card V-S.card)) := by
      refine Finset.sum_le_sum fun S _ => ?_
      unfold f
      rcases le_total S.card (Fintype.card V-S.card) with h|h
      · rw [min_eq_left h]
        exact le_add_of_nonneg_right (pow_nonneg hr _)
      · rw [min_eq_right h]
        exact le_add_of_nonneg_left (pow_nonneg hr _)
    _ = _ := by rw [Finset.sum_add_distrib,all_subsets_size_gen,complemented_subsets_size_gen]; ring

def nontrivialCuts : Finset (Finset V) :=
  Finset.univ.filter (fun S => S≠∅ ∧ S≠Finset.univ)

theorem edge_cut_side_bound (r : ℝ) (hr : 0≤r) :
    (∑ S∈(nontrivialCuts : Finset (Finset V)), r^(min S.card (Fintype.card V-S.card))) ≤
      2*((1+r)^Fintype.card V-1) := by
  let T := (nontrivialCuts : Finset (Finset V))
  have h₁ : (∑ S∈T,r^S.card) ≤ (1+r)^Fintype.card V-1 := by
    have hsub : T ⊆ (Finset.univ : Finset (Finset V)).erase ∅ := by
      intro S hs
      exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hs).2.1,Finset.mem_univ _⟩
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun S : Finset V => r^S.card) hsub
      (fun _ _ _ => by positivity)
    have he := Finset.sum_erase_add (s:=(Finset.univ : Finset (Finset V)))
      (f:=fun S : Finset V => r^S.card) (Finset.mem_univ (∅ : Finset V))
    rw [all_subsets_size_gen] at he
    simp only [Finset.card_empty,pow_zero] at he
    linarith only [h,he]
  have h₂ : (∑ S∈T,r^(Fintype.card V-S.card))=∑ S∈T,r^S.card := by
    unfold T nontrivialCuts
    simp only [Finset.sum_filter]
    let e : Finset V ≃ Finset V := (show Function.Involutive (fun S : Finset V => Sᶜ) from fun S => compl_compl S).toPerm _
    apply Fintype.sum_equiv e
    intro S
    change (if S≠∅ ∧ S≠Finset.univ then r^(Fintype.card V-S.card) else 0)=
      (if Sᶜ≠∅ ∧ Sᶜ≠Finset.univ then r^(Sᶜ).card else 0)
    simp only [Finset.card_compl]
    have he : S≠∅ ∧ S≠Finset.univ ↔ Sᶜ≠∅ ∧ Sᶜ≠Finset.univ := by
      have he1 : Sᶜ=∅ ↔ S=Finset.univ := by
        simpa only [Finset.compl_univ] using (compl_inj_iff (x:=S) (y:=Finset.univ))
      have he2 : Sᶜ=Finset.univ ↔ S=∅ := by
        simpa only [Finset.compl_empty] using (compl_inj_iff (x:=S) (y:=∅))
      simp [he1,he2,and_comm]
    by_cases hp : S≠∅ ∧ S≠Finset.univ
    · rw [if_pos hp,if_pos (he.mp hp)]
    · rw [if_neg hp,if_neg (fun hh => hp (he.mpr hh))]
  have h :
      (∑ S∈T,r^(min S.card (Fintype.card V-S.card)))≤
       ∑ S∈T,(r^S.card+r^(Fintype.card V-S.card)) := by
    refine Finset.sum_le_sum fun S _ => ?_
    rcases le_total S.card (Fintype.card V-S.card) with h|h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (pow_nonneg hr _)
    · rw [min_eq_right h]
      exact le_add_of_nonneg_left (pow_nonneg hr _)
  rw [Finset.sum_add_distrib,h₂] at h
  linarith only [h,h₁]

end JSP960.BookPrivateCavity.SameM.Reservoir
