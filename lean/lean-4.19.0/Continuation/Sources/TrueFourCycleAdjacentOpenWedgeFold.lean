module

-- Source-only: a signed carrier can be extended by zero before dense row aggregation.
public import TrueFourCycleAdjacentWedgeKeys
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped Classical BigOperators
noncomputable section
local instance (n : ℕ) : Fintype (AdjacentWedgeKey n) := by
  unfold AdjacentWedgeKey
  exact Fintype.ofFinite _

def adjacentOpenDenseWedge {n : ℕ} (K : AdjacentWedgeKey n→ℝ) (v a c : Fin n) : ℝ :=
  if h : v≠a ∧ v≠c ∧ a≠c then K ⟨(v,a,c),h⟩ else 0

theorem adjacent_open_dense_wedge_fold {n : ℕ} (K : AdjacentWedgeKey n→ℝ) :
    (∑ w : AdjacentWedgeKey n,K w)=
      ∑ v : Fin n,∑ a : Fin n,∑ c : Fin n,adjacentOpenDenseWedge K v a c := by
  classical
  let S (z : Fin n×(Fin n×Fin n)) := z.1≠z.2.1 ∧ z.1≠z.2.2 ∧ z.2.1≠z.2.2
  let F (z : Fin n×(Fin n×Fin n)) := adjacentOpenDenseWedge K z.1 z.2.1 z.2.2
  have h := Fintype.sum_subtype_add_sum_subtype S F
  have hG : (∑ z : {z // S z},F z.val)=(∑ w : AdjacentWedgeKey n,K w) := by
    let E : {z // S z}≃AdjacentWedgeKey n := Equiv.refl _
    have hE := Equiv.sum_comp E K
    have hP (z : {z // S z}) : F z.val=K (E z) := by
      unfold F adjacentOpenDenseWedge
      exact dite_eq_left z.property
    simp_rw [hP]
    exact hE
  have hZ : (∑ z : {z // ¬S z},F z.val)=0 := by
    apply Finset.sum_eq_zero
    intro z _
    unfold F adjacentOpenDenseWedge
    exact dite_eq_right z.property
  rw [hG,hZ,add_zero] at h
  exact h.trans (by simp only [Fintype.sum_prod_type,F])

/-- A nonvanishing first spoke is essential: only its actual occupied
row pays the per-anchor norm, rather than all n candidate labels. -/
theorem adjacent_open_wedge_free_mass_of_rows {n : ℕ} (K : AdjacentWedgeKey n→ℝ)
    (H : Fin n→Finset (Fin n)) (B D : ℝ) (hB : 0≤B)
    (hD : ∀ v,(H v).card≤D)
    (hLive : ∀ w,w.a∉H w.v → K w=0)
    (hRows : ∀ v a,a∈H v→
      (∑ c : Fin n,|adjacentOpenDenseWedge K v a c|)≤B) :
    (∑ w : AdjacentWedgeKey n,|K w|)≤(n:ℝ)*D*B := by
  classical
  have hA (v a c : Fin n) :
      adjacentOpenDenseWedge (fun w=>|K w|) v a c=|adjacentOpenDenseWedge K v a c| := by
    by_cases h : v≠a ∧ v≠c ∧ a≠c <;> simp [adjacentOpenDenseWedge,h]
  rw [adjacent_open_dense_wedge_fold]
  simp_rw [hA]
  have hPay (v : Fin n) : (∑ a : Fin n,∑ c : Fin n,|adjacentOpenDenseWedge K v a c|)≤D*B := by
    have hEq (a : Fin n) :
        (∑ c : Fin n,|adjacentOpenDenseWedge K v a c|) ≤ (if a∈H v then B else 0) := by
      by_cases ha : a∈H v
      · rw [ite_eq_left ha]
        exact hRows v a ha
      · rw [ite_eq_right ha]
        have hC (c : Fin n) : adjacentOpenDenseWedge K v a c=0 := by
          unfold adjacentOpenDenseWedge
          split
          · exact hLive _ ha
          · rfl
        simp only [hC,abs_zero,Finset.sum_const_zero,le_refl]
    calc
      _≤∑ a : Fin n,if a∈H v then B else 0 := Finset.sum_le_sum (fun a _=>hEq a)
      _=((H v).card:ℝ)*B := by
        rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
        simp [Finset.sum_const,nsmul_eq_mul]
      _≤_ := mul_le_mul_of_nonneg_right (hD v) hB
  exact (Finset.sum_le_sum (fun v _=>hPay v)).trans_eq
    (by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring)

#print axioms adjacent_open_wedge_free_mass_of_rows
end
end JSP960.TrueFourCycle
