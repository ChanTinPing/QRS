module

public import CriticalQueryTrueResidualForestUniformWeightedFirst
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem uniform_face_moment_sum {J : Type*} [Fintype J] (q : FiniteLaw (Finset V)) (S : Finset V)
    (f : J→Finset V→ℝ) :
    uniformFaceMoment q S (fun T=>∑ i,f i T)=∑ i,uniformFaceMoment q S (f i) := by
  unfold uniformFaceMoment
  have hE (T : Finset V) :
      (if S⊆T then q.mass T*(∑ i,f i T) else 0)=
        ∑ i,if S⊆T then q.mass T*f i T else 0 := by
    by_cases h : S⊆T <;> simp [h,mul_sum]
  simp only [hE,←sum_div]
  rw [sum_comm]

theorem uniform_face_present_sum_square (q : FiniteLaw (Finset V)) (S : Finset V)
    (g : UniformFaceSites q S→ℝ) (T : Finset V) :
    (uniformFacePresentSum q S g T)^2 =
      (uniformFacePresentSum q S (fun x=>(g x)^2) T)+
      ∑ x,∑ y,if x≠y ∧ x.val∈T ∧ y.val∈T then g x*g y else 0 := by
  classical
  let v := fun x : UniformFaceSites q S=>if x.val∈T then g x else 0
  have h (x : UniformFaceSites q S) :
      (∑ y,v x*v y)=(if x.val∈T then (g x)^2 else 0)+
        ∑ y,if x≠y ∧ x.val∈T ∧ y.val∈T then g x*g y else 0 := by
    rw [←sum_erase_add _ _ (mem_univ x),add_comm]
    have hD : v x*v x=(if x.val∈T then (g x)^2 else 0) := by unfold v; split_ifs <;> ring
    rw [hD]
    congr 1
    symm
    rw [←sum_erase_add _ _ (mem_univ x)]
    simp only [ne_self_iff_false,false_and,if_false,add_zero]
    apply sum_congr rfl
    intro y hy
    have hn : x≠y := (mem_erase.mp hy).1.symm
    unfold v
    by_cases hx : x.val∈T <;> by_cases hy' : y.val∈T <;> simp [hn,hx,hy']
  unfold uniformFacePresentSum
  change (∑ x,v x)^2=_
  rw [pow_two,mul_sum]
  simp only [sum_mul]
  rw [sum_comm]
  simp only [h,sum_add_distrib]

theorem uniform_face_distinct_pair_moment (q : FiniteLaw (Finset V)) (m : ℕ) (S : Finset V)
    (hm : S.card+1<m) (hS : 0<uniformFaceMass q S)
    (g : UniformFaceSites q S→ℝ) :
    uniformFaceMoment q S (fun T=>∑ x,∑ y,if x≠y ∧ x.val∈T ∧ y.val∈T then g x*g y else 0)=
      (((m-S.card:ℕ):ℝ)*((m-(S.card+1):ℕ):ℝ))*
        ∑ x,∑ y,uniformFaceStepMass q m S x*uniformFacePairStep q m S x y*g x*g y := by
  classical
  let k := ((m-S.card:ℕ):ℝ)
  let l := ((m-(S.card+1):ℕ):ℝ)
  have hk : 0<k := by unfold k; exact_mod_cast Nat.sub_pos_of_lt (by omega : S.card<m)
  have hl : 0<l := by unfold l; exact_mod_cast Nat.sub_pos_of_lt hm
  simp only [uniform_face_moment_sum,mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [uniform_face_pair_joint_exact q m S hm hS x y]
  by_cases hxy : x=y
  · simp [hxy,uniformFaceMoment]
  · rw [if_neg hxy]
    unfold uniformFaceMoment uniformFaceMass at *
    have hN (T : Finset V) :
      (if S⊆T then q.mass T*(if x≠y ∧ x.val∈T ∧ y.val∈T then g x*g y else 0) else 0)=
       (if insert y.val (insert x.val S)⊆T then q.mass T else 0)*(g x*g y) := by
      by_cases h : S⊆T <;> by_cases hx : x.val∈T <;> by_cases hy : y.val∈T <;>
        simp [h,hx,hy,hxy,insert_subset_iff]
    simp only [hN,←sum_mul]
    have hN0 : ((m-S.card:ℕ):ℝ)≠0 := hk.ne'
    have hN1 : ((m-(S.card+1):ℕ):ℝ)≠0 := hl.ne'
    field_simp [hN0,hN1,hS.ne']
    ring
end
end JSP960.CriticalQuery.Predictable
