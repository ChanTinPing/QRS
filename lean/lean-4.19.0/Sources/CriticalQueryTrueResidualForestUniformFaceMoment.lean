module

public import CriticalQueryTrueResidualForestUniformGarland
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def uniformFaceMoment (q : FiniteLaw (Finset V)) (S : Finset V) (f : Finset V→ℝ) : ℝ :=
  (∑ T,if S⊆T then q.mass T*f T else 0)/uniformFaceMass q S

def uniformFaceVariance (q : FiniteLaw (Finset V)) (S : Finset V) (f : Finset V→ℝ) : ℝ :=
  uniformFaceMoment q S (fun T=>(f T)^2)-(uniformFaceMoment q S f)^2

theorem uniform_face_mass_zero_coord (q : FiniteLaw (Finset V)) (S T : Finset V)
    (hST : S⊆T) (hS : uniformFaceMass q S=0) : q.mass T=0 := by
  have h := single_le_sum (f:=fun W=>if S⊆W then q.mass W else 0)
    (fun W _=>by split_ifs; exact q.nonneg W; exact le_rfl) (mem_univ T)
  change (if S⊆T then q.mass T else 0)≤uniformFaceMass q S at h
  rw [ite_eq_left hST,hS] at h
  exact le_antisymm h (q.nonneg T)

theorem uniform_face_sum_signed_extensions (q : FiniteLaw (Finset V)) (m : ℕ)
    (hr : ∀ T,0<q.mass T→T.card=m) (S : Finset V) (f : Finset V→ℝ) :
    (∑ x : UniformFaceSites q S, ∑ T,if insert x.val S⊆T then q.mass T*f T else 0)=
      ((m-S.card:ℕ):ℝ)*(∑ T,if S⊆T then q.mass T*f T else 0) := by
  rw [sum_coe_sort (uniformFaceLinkSupport q S)
    (fun x=>∑ T,if insert x S⊆T then q.mass T*f T else 0),
    uniformFaceLinkSupport,sum_filter]
  have h0 (x : V) (h : ¬0<uniformFaceMass q (insert x S)) :
      (∑ T,if insert x S⊆T then q.mass T*f T else 0)=0 := by
    apply sum_eq_zero
    intro T _
    by_cases hST : insert x S⊆T
    · rw [ite_eq_left hST,uniform_face_mass_zero_coord q _ _ hST
        (le_antisymm (le_of_not_gt h) (uniform_face_mass_nonneg _ _)),zero_mul]
    · exact ite_eq_right hST
  have he (x : V) :
      (if 0<uniformFaceMass q (insert x S) then ∑ T,if insert x S⊆T then q.mass T*f T else 0
        else 0)=(∑ T,if insert x S⊆T then q.mass T*f T else 0) := by split; rfl; exact (h0 x ‹_›).symm
  simp_rw [he]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro T _
  by_cases hS : S⊆T
  · have hE (x : V) : insert x S⊆T ↔ x∈T := by simp [insert_subset_iff,hS]
    simp_rw [hE]
    rw [←sum_filter,ite_eq_left hS]
    have hEq : ((univ\S).filter (·∈T))=T\S := by ext x; simp [and_comm]
    rw [hEq,sum_const,nsmul_eq_mul]
    by_cases h : 0<q.mass T
    · rw [card_sdiff_of_subset hS,hr T h]
    · rw [le_antisymm (le_of_not_gt h) (q.nonneg T),zero_mul,mul_zero,mul_zero]
  · have hNo (x : V) : ¬(insert x S⊆T) := fun h=>hS ((subset_insert _ _).trans h)
    simp [hNo,hS]

theorem uniform_face_moment_tower (q : FiniteLaw (Finset V)) (m : ℕ)
    (hr : ∀ T,0<q.mass T→T.card=m) (S : Finset V)
    (hm : S.card<m) (hS : 0<uniformFaceMass q S) (f : Finset V→ℝ) :
    (∑ x,uniformFaceStepMass q m S x*uniformFaceMoment q (insert x.val S) f)=uniformFaceMoment q S f := by
  have hE (x : UniformFaceSites q S) :
      uniformFaceStepMass q m S x*uniformFaceMoment q (insert x.val S) f=
        (∑ T,if insert x.val S⊆T then q.mass T*f T else 0)/
          (((m-S.card:ℕ):ℝ)*uniformFaceMass q S) := by
    unfold uniformFaceStepMass uniformFaceMoment
    have hp := ((uniform_face_link_support_mem q S _).mp x.property).2
    have hN : ((m-S.card:ℕ):ℝ)≠0 := by exact_mod_cast (Nat.sub_pos_of_lt hm).ne'
    field_simp [hp.ne',hN,hS.ne']
  simp only [hE,←sum_div,uniform_face_sum_signed_extensions q m hr]
  unfold uniformFaceMoment
  have hN : ((m-S.card:ℕ):ℝ)≠0 := by exact_mod_cast (Nat.sub_pos_of_lt hm).ne'
  exact mul_div_mul_left _ _ hN

end
end JSP960.CriticalQuery.Predictable
