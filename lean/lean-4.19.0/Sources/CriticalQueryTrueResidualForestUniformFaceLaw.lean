module

public import CriticalQueryTrueResidualForestGarlandWeighted
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def uniformFaceMass (q : FiniteLaw (Finset V)) (S : Finset V) : ℝ :=
  ∑ T,if S⊆T then q.mass T else 0

theorem uniform_face_mass_nonneg (q : FiniteLaw (Finset V)) (S : Finset V) :
    0≤uniformFaceMass q S := by
  unfold uniformFaceMass
  exact sum_nonneg (fun T _=>by split_ifs; exact q.nonneg T; exact le_rfl)

theorem uniform_face_mass_antitone (q : FiniteLaw (Finset V)) :
    Antitone (uniformFaceMass q) := by
  intro S R hSR
  change S⊆R at hSR
  unfold uniformFaceMass
  apply sum_le_sum
  intro T _
  by_cases h : R⊆T
  · simp [h,hSR.trans h]
  · rw [ite_eq_right h]
    split_ifs
    · exact q.nonneg T
    · exact le_rfl

theorem uniform_face_mass_extend_sum (q : FiniteLaw (Finset V)) (m : ℕ)
    (hr : ∀ T,0<q.mass T → T.card=m) (S : Finset V) :
    (∑ x∈(univ\S),uniformFaceMass q (insert x S))=
      ((m-S.card:ℕ):ℝ)*uniformFaceMass q S := by
  classical
  unfold uniformFaceMass
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro T _
  by_cases hST : S⊆T
  · have hCheck (x : V) : (insert x S⊆T) ↔ x∈T := by simp [insert_subset_iff,hST]
    simp_rw [hCheck]
    rw [←sum_filter]
    have hEq : ((univ\S).filter (fun x=>x∈T))=T\S := by
      ext x
      simp [and_comm]
    rw [hEq,sum_const,nsmul_eq_mul,ite_eq_left hST]
    by_cases h : 0<q.mass T
    · rw [card_sdiff_of_subset hST,hr T h]
    · rw [le_antisymm (le_of_not_gt h) (q.nonneg T)]
      simp only [mul_zero]
  · have hNo (x : V) : ¬(insert x S⊆T) := fun h=>hST ((subset_insert _ _).trans h)
    simp [hNo,hST]

theorem uniform_face_mass_valid_growth (q : FiniteLaw (Finset V)) (m : ℕ)
    (hr : ∀ T,0<q.mass T→T.card=m) (S : Finset V) (hS : 0<uniformFaceMass q S) :
    S.card≤m := by
  have h : ∃ T, S⊆T ∧ 0<q.mass T := by
    by_contra! h
    have h0 : uniformFaceMass q S=0 := by
      unfold uniformFaceMass
      apply sum_eq_zero
      intro T _
      by_cases hs : S⊆T
      · exact (ite_eq_left hs).trans (le_antisymm (h T hs) (q.nonneg T))
      · exact ite_eq_right hs
    rw [h0] at hS
    exact (lt_irrefl _ hS)
  obtain ⟨T,hst,hq⟩ := h
  exact (card_le_card hst).trans_eq (hr T hq)

def uniformFaceLinkSupport (q : FiniteLaw (Finset V)) (S : Finset V) : Finset V :=
  (univ\S).filter (fun x=>0<uniformFaceMass q (insert x S))

theorem uniform_face_link_support_mem (q : FiniteLaw (Finset V)) (S : Finset V) (x : V) :
    x∈uniformFaceLinkSupport q S ↔ x∉S ∧ 0<uniformFaceMass q (insert x S) := by
  simp [uniformFaceLinkSupport]

theorem uniform_face_link_support_sum (q : FiniteLaw (Finset V)) (m : ℕ)
    (hr : ∀ T,0<q.mass T→T.card=m) (S : Finset V) :
    (∑ x∈uniformFaceLinkSupport q S,uniformFaceMass q (insert x S))=
      ((m-S.card:ℕ):ℝ)*uniformFaceMass q S := by
  rw [←uniform_face_mass_extend_sum q m hr]
  unfold uniformFaceLinkSupport
  rw [sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases h : 0<uniformFaceMass q (insert x S)
  · exact ite_eq_left h
  · rw [ite_eq_right h,le_antisymm (le_of_not_gt h) (uniform_face_mass_nonneg _ _)]

end
end JSP960.CriticalQuery.Predictable
