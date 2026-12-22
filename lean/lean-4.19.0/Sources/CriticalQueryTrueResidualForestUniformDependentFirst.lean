module

public import CriticalQueryTrueResidualForestUniformWeightedFirst
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem uniform_face_dependent_first (q : FiniteLaw (Finset V)) (m : ℕ) (S : Finset V)
    (hm : S.card<m) (hS : 0<uniformFaceMass q S)
    (f : UniformFaceSites q S→Finset V→ℝ) :
    (∑ x,uniformFaceStepMass q m S x*uniformFaceMoment q (insert x.val S) (f x))=
      uniformFaceMoment q S (fun T=>∑ x,if x.val∈T then f x T else 0)/((m-S.card:ℕ):ℝ) := by
  let k := ((m-S.card:ℕ):ℝ)
  have hk : 0<k := by unfold k; exact_mod_cast Nat.sub_pos_of_lt hm
  have hCut (x : UniformFaceSites q S) :
      uniformFaceStepMass q m S x*uniformFaceMoment q (insert x.val S) (f x)=
      (∑ T,if insert x.val S⊆T then q.mass T*f x T else 0)/(k*uniformFaceMass q S) := by
    have hx := ((uniform_face_link_support_mem q S _).mp x.property).2
    unfold uniformFaceStepMass uniformFaceMoment
    change (uniformFaceMass q (insert x.val S)/(k*uniformFaceMass q S))*
      ((∑ T,if insert x.val S⊆T then q.mass T*f x T else 0)/uniformFaceMass q (insert x.val S))=_
    field_simp [hx.ne',hk.ne',hS.ne']
  simp_rw [hCut]
  rw [←sum_div,sum_comm]
  have hE (T : Finset V) :
      (∑ x : UniformFaceSites q S,if insert x.val S⊆T then q.mass T*f x T else 0)=
        if S⊆T then q.mass T*(∑ x : UniformFaceSites q S,if x.val∈T then f x T else 0) else 0 := by
    by_cases h : S⊆T
    · rw [ite_eq_left h,mul_sum]
      have he (x : UniformFaceSites q S) : insert x.val S⊆T ↔ x.val∈T := by simp [h,insert_subset_iff]
      simp only [he]
      exact sum_congr rfl (fun x _=>by split_ifs <;> ring)
    · rw [ite_eq_right h]
      apply sum_eq_zero
      intro x _
      exact ite_eq_right (fun hh=>h ((subset_insert _ _).trans hh))
  simp_rw [hE]
  unfold uniformFaceMoment
  ring

theorem uniform_face_present_sites_eq (q : FiniteLaw (Finset V)) {S T : Finset V}
    (hST : S⊆T) (hT : 0<q.mass T) :
    (uniformFaceLinkSupport q S).filter (·∈T)=T\S := by
  ext x
  rw [mem_filter,mem_sdiff,uniform_face_link_support_mem]
  constructor
  · exact fun ⟨⟨hS,_⟩,hT⟩=>⟨hT,hS⟩
  · rintro ⟨hXT,hXS⟩
    refine ⟨⟨hXS,?_⟩,hXT⟩
    have hPos : 0≤uniformFaceMass q (insert x S) := uniform_face_mass_nonneg _ _
    by_contra! hn
    exact hT.ne' (uniform_face_mass_zero_coord q _ T (insert_subset_iff.mpr ⟨hXT,hST⟩)
      (le_antisymm hn hPos))

theorem uniform_face_moment_congr_supported (q : FiniteLaw (Finset V)) (S : Finset V)
    (f g : Finset V→ℝ) (h : ∀ T,S⊆T→0<q.mass T→f T=g T) :
    uniformFaceMoment q S f=uniformFaceMoment q S g := by
  unfold uniformFaceMoment
  congr 1
  apply sum_congr rfl
  intro T _
  by_cases hS : S⊆T
  · rw [ite_eq_left hS,ite_eq_left hS]
    by_cases hM : 0<q.mass T
    · rw [h T hS hM]
    · rw [le_antisymm (le_of_not_gt hM) (q.nonneg T),zero_mul,zero_mul]
  · rw [ite_eq_right hS,ite_eq_right hS]

omit [Fintype V] in
theorem uniform_face_double_erase_sum (A : Finset V) (hA : 0<A.card) (f : V→ℝ) :
    (∑ i∈A,∑ j∈A.erase i,f j)=((A.card-1:ℕ):ℝ)*∑ j∈A,f j := by
  have he (i : V) (hi : i∈A) : (∑ j∈A.erase i,f j)=(∑ j∈A,f j)-f i := by
    rw [←sum_erase_add A f hi]; ring
  rw [sum_congr rfl he,sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.cast_sub (by omega),Nat.cast_one]
  ring

end
end JSP960.CriticalQuery.Predictable

