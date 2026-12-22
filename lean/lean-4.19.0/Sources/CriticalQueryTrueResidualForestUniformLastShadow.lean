module

public import CriticalQueryTrueResidualForestUniformDependentFirst
public import CriticalQueryTrueResidualForestUniformFirstVariance
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def uniformFaceLastShadow (q : FiniteLaw (Finset V)) (m : ℕ) (S : Finset V)
    (f : Finset V→ℝ) : ℝ :=
  uniformFaceMoment q S (fun T=>(∑ y∈T\S,f (T.erase y))/((m-S.card:ℕ):ℝ))

theorem uniform_face_last_shadow_tower (q : FiniteLaw (Finset V)) (m : ℕ)
    (hr : ∀ T,0<q.mass T→T.card=m) (S : Finset V)
    (hm : S.card+1<m) (hS : 0<uniformFaceMass q S) (f : Finset V→ℝ) :
    (∑ x,uniformFaceStepMass q m S x*uniformFaceLastShadow q m (insert x.val S) f)=
      uniformFaceLastShadow q m S f := by
  classical
  let l := ((m-(S.card+1):ℕ):ℝ)
  have hl : 0<l := by unfold l; exact_mod_cast Nat.sub_pos_of_lt hm
  unfold uniformFaceLastShadow
  rw [uniform_face_dependent_first q m S (by omega) hS]
  rw [div_eq_mul_inv, mul_comm, ←uniform_face_moment_smul q S]
  apply uniform_face_moment_congr_supported q S
  intro T hST hT
  let A := T\S
  have hA : A.card=m-S.card := by unfold A; rw [card_sdiff_of_subset hST,hr T hT]
  have hA0 : 0<A.card := by omega
  have hAl : ((A.card-1:ℕ):ℝ)=l := by unfold l; rw [hA]; congr 1
  have hH (x : UniformFaceSites q S) :
      (∑ y∈T\insert x.val S,f (T.erase y))/((m-(insert x.val S).card:ℕ):ℝ)=
        (∑ y∈A.erase x.val,f (T.erase y))/l := by
    have hx := ((uniform_face_link_support_mem q S _).mp x.property).1
    have hE : T\insert x.val S=A.erase x.val := by
      ext j
      simp only [A,mem_sdiff,mem_insert,mem_erase,not_or]
      tauto
    rw [hE,card_insert_of_notMem hx]
  have hE : (∑ x : UniformFaceSites q S,if x.val∈T then
      (∑ y∈T\insert x.val S,f (T.erase y))/((m-(insert x.val S).card:ℕ):ℝ) else 0)=
        (∑ y∈A,f (T.erase y)) := by
    simp_rw [hH]
    rw [sum_coe_sort (uniformFaceLinkSupport q S)
      (fun x=>if x∈T then (∑ y∈A.erase x,f (T.erase y))/l else 0),←sum_filter,
      uniform_face_present_sites_eq q hST hT]
    rw [←sum_div,uniform_face_double_erase_sum A hA0,hAl]
    exact mul_div_cancel_left₀ _ hl.ne'
  rw [hE, div_eq_mul_inv, mul_comm]

theorem uniform_face_last_shadow_one (q : FiniteLaw (Finset V)) (m : ℕ)
    (hr : ∀ T,0<q.mass T→T.card=m) (S : Finset V)
    (hm : S.card+1=m) (hS : 0<uniformFaceMass q S) (f : Finset V→ℝ) :
    uniformFaceLastShadow q m S f=f S := by
  have hN : m-S.card=1 := by omega
  unfold uniformFaceLastShadow
  have hE : uniformFaceMoment q S (fun (T : Finset V)=>(∑ y∈T\S,f (T.erase y))/((m-S.card:ℕ):ℝ))=
      uniformFaceMoment q S (fun _=>f S) := by
    apply uniform_face_moment_congr_supported q S
    intro T hST hT
    have hOne : (T\S).card=1 := by rw [card_sdiff_of_subset hST,hr T hT,hN]
    obtain ⟨x,hx⟩ := card_eq_one.mp hOne
    have he : T.erase x=S := by
      ext j
      constructor
      · intro h
        by_contra hs
        have hi : j∈T\S := mem_sdiff.mpr ⟨(mem_erase.mp h).2,hs⟩
        rw [hx,mem_singleton] at hi
        exact (mem_erase.mp h).1 hi
      · intro h
        have hX : x∈T\S := by rw [hx]; simp
        exact mem_erase.mpr ⟨fun he=>(mem_sdiff.mp hX).2 (he ▸ h),hST h⟩
    rw [hx,sum_singleton,he,hN,Nat.cast_one,div_one]
  rw [hE]
  simpa only [mul_one,uniform_face_moment_one q S hS] using uniform_face_moment_smul q S (f S) (fun _=>1)

theorem uniform_face_poincare_from_all_links (q : FiniteLaw (Finset V)) (m : ℕ)
    (hr : ∀ T,0<q.mass T→T.card=m)
    (hLinks : ∀ S, S.card+1<m→0<uniformFaceMass q S→uniformFaceNegative q m S)
    (S : Finset V) (hm : S.card<m) (hS : 0<uniformFaceMass q S) (f : Finset V→ℝ) :
    uniformFaceVariance q S f≤((m-S.card:ℕ):ℝ)*
      uniformFaceLastShadow q m S (fun R=>uniformFaceVariance q R f) := by
  let v := fun R=>uniformFaceVariance q R f
  have h (k : ℕ) (R : Finset V) (hR : m-R.card=k) (hM : R.card<m) (hP : 0<uniformFaceMass q R) :
      v R≤((m-R.card:ℕ):ℝ)*uniformFaceLastShadow q m R v := by
    induction k using Nat.strong_induction_on generalizing R with
    | ind k ih =>
      by_cases he : R.card+1=m
      · rw [uniform_face_last_shadow_one q m hr R he hP,show m-R.card=1 by omega,Nat.cast_one,one_mul]
      have hlt : R.card+1<m := by omega
      let l := ((m-(R.card+1):ℕ):ℝ)
      let k' := ((m-R.card:ℕ):ℝ)
      have hl : 0<l := by unfold l; exact_mod_cast Nat.sub_pos_of_lt hlt
      have hk' : 0≤k' := Nat.cast_nonneg _
      have he : k'-1=l := by
        have hSub : m-R.card=(m-(R.card+1))+1 := by omega
        unfold l k'
        rw [hSub,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      have hStep := uniform_face_first_step_variance q m hr R hlt hP (hLinks R hlt hP) f
      change (k'-1)*v R≤ k'*∑ x,uniformFaceStepMass q m R x*v (insert x.val R) at hStep
      rw [he] at hStep
      have hC : (∑ x,uniformFaceStepMass q m R x*v (insert x.val R))≤
          l*∑ x,uniformFaceStepMass q m R x*uniformFaceLastShadow q m (insert x.val R) v := by
        rw [mul_sum]
        apply sum_le_sum
        intro x _
        have hx := (uniform_face_link_support_mem q R _).mp x.property
        have hCard : (insert x.val R).card=R.card+1 := card_insert_of_notMem hx.1
        have hI := ih (m-(R.card+1)) (by omega) (insert x.val R) (by rw [hCard]) (by rwa [hCard]) hx.2
        rw [hCard] at hI
        have hA := mul_le_mul_of_nonneg_left hI (uniform_face_step_mass_pos q m R hM hP x).le
        exact hA.trans_eq (by change _=l*_; ring)
      rw [uniform_face_last_shadow_tower q m hr R hlt hP v] at hC
      apply (mul_le_mul_iff_right₀ hl).mp
      exact (hStep.trans (mul_le_mul_of_nonneg_left hC hk')).trans_eq (by ring)
  exact h _ S rfl hm hS

end
end JSP960.CriticalQuery.Predictable

