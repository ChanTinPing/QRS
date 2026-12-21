module

public import CriticalQueryTrueResidualForestUniformFaceLaw
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev UniformFaceSites (q : FiniteLaw (Finset V)) (S : Finset V) :=
  {x : V // x∈uniformFaceLinkSupport q S}

def uniformFaceStepMass (q : FiniteLaw (Finset V)) (m : ℕ) (S : Finset V)
    (x : UniformFaceSites q S) : ℝ :=
    uniformFaceMass q (insert x.val S)/(((m-S.card:ℕ):ℝ)*uniformFaceMass q S)

def uniformFacePairStep (q : FiniteLaw (Finset V)) (m : ℕ) (S : Finset V)
    (x y : UniformFaceSites q S) : ℝ :=
    if x=y then 0 else uniformFaceMass q (insert y.val (insert x.val S))/
      (((m-(S.card+1):ℕ):ℝ)*uniformFaceMass q (insert x.val S))

theorem uniform_face_step_mass_pos (q : FiniteLaw (Finset V)) (m : ℕ) (S : Finset V)
    (hm : S.card<m) (hS : 0<uniformFaceMass q S) (x : UniformFaceSites q S) :
    0<uniformFaceStepMass q m S x := by
  exact div_pos ((uniform_face_link_support_mem q S _).mp x.property).2
    (mul_pos (by exact_mod_cast Nat.sub_pos_of_lt hm) hS)

theorem uniform_face_step_mass_total (q : FiniteLaw (Finset V)) (m : ℕ)
    (hr : ∀ T,0<q.mass T→T.card=m) (S : Finset V)
    (hm : S.card<m) (hS : 0<uniformFaceMass q S) :
    ∑ x : UniformFaceSites q S,uniformFaceStepMass q m S x=1 := by
  unfold uniformFaceStepMass
  rw [←sum_div,sum_coe_sort (uniformFaceLinkSupport q S)
    (fun x=>uniformFaceMass q (insert x S)),uniform_face_link_support_sum q m hr]
  exact div_self (mul_pos (by exact_mod_cast Nat.sub_pos_of_lt hm) hS).ne'

theorem uniform_face_pair_step_nonneg (q : FiniteLaw (Finset V)) (m : ℕ) (S : Finset V)
    (x y : UniformFaceSites q S) : 0≤uniformFacePairStep q m S x y := by
  unfold uniformFacePairStep
  split_ifs
  · exact le_rfl
  · exact div_nonneg (uniform_face_mass_nonneg _ _)
      (mul_nonneg (Nat.cast_nonneg _) (uniform_face_mass_nonneg _ _))

theorem uniform_face_pair_joint_exact (q : FiniteLaw (Finset V)) (m : ℕ) (S : Finset V)
    (hm : S.card+1<m) (hS : 0<uniformFaceMass q S) (x y : UniformFaceSites q S) :
    uniformFaceStepMass q m S x*uniformFacePairStep q m S x y=
    if x=y then 0 else uniformFaceMass q (insert y.val (insert x.val S))/
      ((((m-S.card:ℕ):ℝ)*((m-(S.card+1):ℕ):ℝ))*uniformFaceMass q S) := by
  by_cases h : x=y
  · simp [h,uniformFacePairStep]
  · simp only [uniformFaceStepMass,uniformFacePairStep,if_neg h]
    have hV := ((uniform_face_link_support_mem q S _).mp x.property).2
    have hD1 : ((m-S.card:ℕ):ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt (Nat.sub_pos_of_lt (by omega : S.card<m))
    have hD2 : ((m-(S.card+1):ℕ):ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt (Nat.sub_pos_of_lt hm)
    field_simp [hV.ne',hS.ne',hD1,hD2]
    ring

theorem uniform_face_pair_reversible (q : FiniteLaw (Finset V)) (m : ℕ) (S : Finset V)
    (hm : S.card+1<m) (hS : 0<uniformFaceMass q S) (x y : UniformFaceSites q S) :
    uniformFaceStepMass q m S x*uniformFacePairStep q m S x y=
      uniformFaceStepMass q m S y*uniformFacePairStep q m S y x := by
  rw [uniform_face_pair_joint_exact q m S hm hS x y,uniform_face_pair_joint_exact q m S hm hS y x]
  by_cases he : x=y
  · simp [he]
  · simp [he,Ne.symm he,insert_comm]

theorem uniform_face_link_next_sub (q : FiniteLaw (Finset V)) (S : Finset V)
    (x : UniformFaceSites q S) :
    uniformFaceLinkSupport q (insert x.val S)⊆uniformFaceLinkSupport q S := by
  intro y hy
  obtain ⟨hY,hP⟩ := (uniform_face_link_support_mem q _ _).mp hy
  exact (uniform_face_link_support_mem q _ _).mpr
    ⟨fun hs=>hY (mem_insert_of_mem hs),
      hP.trans_le (uniform_face_mass_antitone q (Finset.insert_subset_insert y (subset_insert _ _)))⟩

theorem uniform_face_pair_rows (q : FiniteLaw (Finset V)) (m : ℕ)
    (hr : ∀ T,0<q.mass T→T.card=m) (S : Finset V)
    (hm : S.card+1<m) (x : UniformFaceSites q S) :
    ∑ y : UniformFaceSites q S,uniformFacePairStep q m S x y=1 := by
  classical
  have hX := (uniform_face_link_support_mem q S _).mp x.property
  have hCard : (insert x.val S).card=S.card+1 := card_insert_of_not_mem hX.1
  unfold uniformFacePairStep
  have hEq : (∑ y : UniformFaceSites q S,if x=y then 0 else
    uniformFaceMass q (insert y.val (insert x.val S))/
      (((m-(S.card+1):ℕ):ℝ)*uniformFaceMass q (insert x.val S))) =
       ∑ y∈uniformFaceLinkSupport q (insert x.val S),
        uniformFaceMass q (insert y (insert x.val S))/
          (((m-(S.card+1):ℕ):ℝ)*uniformFaceMass q (insert x.val S)) := by
    let u (y : V) := uniformFaceMass q (insert y (insert x.val S))/
          (((m-(S.card+1):ℕ):ℝ)*uniformFaceMass q (insert x.val S))
    have hd (y : UniformFaceSites q S) : (if x=y then 0 else u y.val) =
        if y.val∈uniformFaceLinkSupport q (insert x.val S) then u y.val else 0 := by
      by_cases he : x=y
      · subst y
        simp [uniform_face_link_support_mem]
      · have hy := ((uniform_face_link_support_mem q S _).mp y.property).1
        have hne : y.val≠x.val := fun h=>he (Subtype.ext h.symm)
        by_cases hP : 0<uniformFaceMass q (insert y.val (insert x.val S))
        · have hIn := (uniform_face_link_support_mem q (insert x.val S) y.val).mpr
            ⟨by simp [hne,hy],hP⟩
          simp [he,hIn]
        · have hNot : y.val∉uniformFaceLinkSupport q (insert x.val S) :=
            fun h=>(hP (((uniform_face_link_support_mem q _ _).mp h).2))
          have hu : u y.val=0 := by
            unfold u
            rw [le_antisymm (le_of_not_gt hP) (uniform_face_mass_nonneg _ _),zero_div]
          simp [he,hNot,hu]
    simp_rw [show ∀ y : UniformFaceSites q S,
      (if x=y then 0 else
        uniformFaceMass q (insert y.val (insert x.val S))/
          (((m-(S.card+1):ℕ):ℝ)*uniformFaceMass q (insert x.val S))) =
      if y.val∈uniformFaceLinkSupport q (insert x.val S) then u y.val else 0 from hd]
    rw [sum_coe_sort (uniformFaceLinkSupport q S)
      (fun y=>if y∈uniformFaceLinkSupport q (insert x.val S) then u y else 0),←sum_filter]
    have hEq : (uniformFaceLinkSupport q S).filter (·∈uniformFaceLinkSupport q (insert x.val S))=
        uniformFaceLinkSupport q (insert x.val S) := by
      rw [filter_mem_eq_inter,inter_eq_right.mpr (uniform_face_link_next_sub q S x)]
    rw [hEq]
  rw [hEq,←sum_div,uniform_face_link_support_sum q m hr,hCard]
  exact div_self (mul_pos (by exact_mod_cast Nat.sub_pos_of_lt hm) hX.2).ne'

end
end JSP960.CriticalQuery.Predictable
