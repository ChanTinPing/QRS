module

public import CriticalQueryTrueResidualForestUniformFaceMoment
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def uniformFacePresentSum (q : FiniteLaw (Finset V)) (S : Finset V)
    (g : UniformFaceSites q S→ℝ) (T : Finset V) : ℝ :=
  ∑ x : UniformFaceSites q S,if x.val∈T then g x else 0

theorem uniform_face_weighted_first (q : FiniteLaw (Finset V)) (m : ℕ) (S : Finset V)
    (hm : S.card<m) (hS : 0<uniformFaceMass q S)
    (g : UniformFaceSites q S→ℝ) (f : Finset V→ℝ) :
    (∑ x,uniformFaceStepMass q m S x*g x*uniformFaceMoment q (insert x.val S) f)=
      uniformFaceMoment q S (fun T=>uniformFacePresentSum q S g T*f T)/((m-S.card:ℕ):ℝ) := by
  let k := ((m-S.card:ℕ):ℝ)
  have hk : 0<k := by unfold k; exact_mod_cast Nat.sub_pos_of_lt hm
  have hCut (x : UniformFaceSites q S) :
      uniformFaceStepMass q m S x*g x*uniformFaceMoment q (insert x.val S) f=
      (∑ T,if insert x.val S⊆T then q.mass T*g x*f T else 0)/(k*uniformFaceMass q S) := by
    have hx := ((uniform_face_link_support_mem q S _).mp x.property).2
    have he : (∑ T,if insert x.val S⊆T then q.mass T*g x*f T else 0)=
        g x*∑ T,if insert x.val S⊆T then q.mass T*f T else 0 := by
      rw [mul_sum]; apply sum_congr rfl; intro T _; split_ifs <;> ring
    rw [he]
    change uniformFaceMass q (insert x.val S)/(k*uniformFaceMass q S)*g x*
      ((∑ T,if insert x.val S⊆T then q.mass T*f T else 0)/uniformFaceMass q (insert x.val S))=_
    field_simp [hx.ne',hk.ne',hS.ne']
  simp_rw [hCut]
  rw [←sum_div,sum_comm]
  have hE (T : Finset V) :
      (∑ x : UniformFaceSites q S,if insert x.val S⊆T then q.mass T*g x*f T else 0)=
        if S⊆T then q.mass T*(uniformFacePresentSum q S g T*f T) else 0 := by
    by_cases h : S⊆T
    · rw [ite_eq_left h]
      have he (x : UniformFaceSites q S) : insert x.val S⊆T ↔ x.val∈T := by simp [h,insert_subset_iff]
      simp only [he,uniformFacePresentSum,mul_sum,sum_mul]
      exact sum_congr rfl (fun x _=>by split_ifs <;> ring)
    · rw [ite_eq_right h]
      apply sum_eq_zero
      intro x _
      exact ite_eq_right (fun hh=>h ((subset_insert _ _).trans hh))
  simp_rw [hE]
  unfold uniformFaceMoment
  ring

theorem uniform_face_moment_one (q : FiniteLaw (Finset V)) (S : Finset V) (hS : 0<uniformFaceMass q S) :
    uniformFaceMoment q S (fun _=>1)=1 := by
  unfold uniformFaceMoment
  simp only [mul_one]
  exact div_self hS.ne'

theorem uniform_face_moment_nonneg (q : FiniteLaw (Finset V)) (S : Finset V)
    (f : Finset V→ℝ) (hf : ∀ T,0≤f T) : 0≤uniformFaceMoment q S f := by
  unfold uniformFaceMoment
  apply div_nonneg _ (uniform_face_mass_nonneg q S)
  exact sum_nonneg (fun T _=>by split_ifs; exact mul_nonneg (q.nonneg T) (hf T); exact le_rfl)

theorem uniform_face_moment_add (q : FiniteLaw (Finset V)) (S : Finset V)
    (f g : Finset V→ℝ) :
    uniformFaceMoment q S (fun T=>f T+g T)=uniformFaceMoment q S f+uniformFaceMoment q S g := by
  unfold uniformFaceMoment
  simp only [mul_add,ite_add_zero,sum_add_distrib,add_div]

theorem uniform_face_moment_smul (q : FiniteLaw (Finset V)) (S : Finset V)
    (c : ℝ) (f : Finset V→ℝ) :
    uniformFaceMoment q S (fun T=>c*f T)=c*uniformFaceMoment q S f := by
  unfold uniformFaceMoment
  have he (T : Finset V) :
      (if S⊆T then q.mass T*(c*f T) else 0)=c*(if S⊆T then q.mass T*f T else 0) := by
    split_ifs <;> ring
  simp only [he,←mul_sum,mul_div_assoc]

theorem uniform_face_moment_sub (q : FiniteLaw (Finset V)) (S : Finset V)
    (f g : Finset V→ℝ) :
    uniformFaceMoment q S (fun T=>f T-g T)=uniformFaceMoment q S f-uniformFaceMoment q S g := by
  simp only [sub_eq_add_neg]
  rw [uniform_face_moment_add]
  congr 1
  simpa only [neg_one_mul] using uniform_face_moment_smul q S (-1) g

end
end JSP960.CriticalQuery.Predictable
