module

public import CriticalQueryCausalRawMarks
@[expose] public section

/-! Explicit finite maximal coupling, including the case where the two
laws coincide. Its first-coordinate disintegration is used to attach a
raw mark only after the genuine child labels have been revealed. -/
namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section
variable {A : Type*} [Fintype A] [DecidableEq A]

def overlapAtom (P Q : FiniteLaw A) (a : A) := min (P.mass a) (Q.mass a)
def overlapDebt (P Q : FiniteLaw A) := 1-∑ a,overlapAtom P Q a

omit [DecidableEq A] in
theorem overlap_debt_eq_halfMassL1 (P Q : FiniteLaw A) : overlapDebt P Q=halfMassL1 P Q := by
  have h (a : A) : |P.mass a-Q.mass a|=(P.mass a+Q.mass a)-2*overlapAtom P Q a := by
    by_cases hh : P.mass a≤Q.mass a
    · rw [abs_of_nonpos (sub_nonpos.mpr hh),overlapAtom,min_eq_left hh]
      ring
    · have ht := le_of_lt (lt_of_not_ge hh)
      rw [abs_of_nonneg (sub_nonneg.mpr ht),overlapAtom,min_eq_right ht]
      ring
  unfold overlapDebt halfMassL1
  simp_rw [h]
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum,P.total,Q.total]
  ring

def overlapJointMass (P Q : FiniteLaw A) (ab : A×A) : ℝ :=
  (if ab.1=ab.2 then overlapAtom P Q ab.1 else 0)+
    (P.mass ab.1-overlapAtom P Q ab.1)*(Q.mass ab.2-overlapAtom P Q ab.2)/overlapDebt P Q

theorem overlap_joint_nonneg (P Q : FiniteLaw A) (ab : A×A) : 0≤overlapJointMass P Q ab := by
  have h0 : 0≤overlapDebt P Q := (overlap_debt_eq_halfMassL1 P Q).symm ▸ halfMassL1_nonneg P Q
  unfold overlapJointMass
  apply add_nonneg
  · split
    · exact le_min (P.nonneg _) (Q.nonneg _)
    · exact le_rfl
  · exact div_nonneg (mul_nonneg (sub_nonneg.mpr (min_le_left _ _)) (sub_nonneg.mpr (min_le_right _ _))) h0

omit [DecidableEq A] in
theorem overlap_residual_sum_left (P Q : FiniteLaw A) :
    ∑ a,(P.mass a-overlapAtom P Q a)=overlapDebt P Q := by
  rw [sum_sub_distrib,P.total,overlapDebt]

omit [DecidableEq A] in
theorem overlap_residual_sum_right (P Q : FiniteLaw A) :
    ∑ a,(Q.mass a-overlapAtom P Q a)=overlapDebt P Q := by
  rw [sum_sub_distrib,Q.total,overlapDebt]

theorem overlap_joint_row (P Q : FiniteLaw A) (a : A) : ∑ b,overlapJointMass P Q (a,b)=P.mass a := by
  have h0 : (∑ b,if a=b then overlapAtom P Q a else 0)=overlapAtom P Q a := by
    rw [sum_eq_single a]
    · simp
    · intro b _ h
      rw [ite_eq_right h.symm]
    · simp
  simp only [overlapJointMass,sum_add_distrib,←sum_div,←mul_sum,overlap_residual_sum_right,h0]
  by_cases hh : overlapDebt P Q=0
  · have hL := single_le_sum (f:=fun a=>P.mass a-overlapAtom P Q a)
      (fun a _=>sub_nonneg.mpr (min_le_left _ _)) (mem_univ a)
    rw [overlap_residual_sum_left,hh] at hL
    simp [hh,show P.mass a=overlapAtom P Q a from by
      exact le_antisymm (sub_nonpos.mp hL) (min_le_left _ _)]
  · rw [mul_div_cancel_right₀ _ hh]
    ring

theorem overlap_joint_col (P Q : FiniteLaw A) (b : A) : ∑ a,overlapJointMass P Q (a,b)=Q.mass b := by
  have h0 : (∑ a,if a=b then overlapAtom P Q a else 0)=overlapAtom P Q b := by
    rw [sum_eq_single b]
    · simp
    · intro a _ h
      rw [ite_eq_right h]
    · simp
  simp only [overlapJointMass,sum_add_distrib,←sum_div,←sum_mul,overlap_residual_sum_left,h0]
  by_cases hh : overlapDebt P Q=0
  · have hR := single_le_sum (f:=fun a=>Q.mass a-overlapAtom P Q a)
      (fun a _=>sub_nonneg.mpr (min_le_right _ _)) (mem_univ b)
    rw [overlap_residual_sum_right,hh] at hR
    simp [hh,show Q.mass b=overlapAtom P Q b from by
      exact le_antisymm (sub_nonpos.mp hR) (min_le_right _ _)]
  · rw [mul_comm (overlapDebt P Q),mul_div_cancel_right₀ _ hh]
    ring

def overlapJoint (P Q : FiniteLaw A) : FiniteLaw (A×A) where
  mass := overlapJointMass P Q
  nonneg := overlap_joint_nonneg P Q
  total := by rw [Fintype.sum_prod_type]; simp only [overlap_joint_row,P.total]

theorem overlap_joint_first (P Q : FiniteLaw A) : mapLaw (overlapJoint P Q) Prod.fst=P := by
  apply eqLaw_of_mass
  funext a
  rw [fst_map_mass]
  exact overlap_joint_row P Q a

theorem overlap_joint_second (P Q : FiniteLaw A) : mapLaw (overlapJoint P Q) Prod.snd=Q := by
  apply eqLaw_of_mass
  funext b
  change (∑ ab : A×A,if ab.2=b then overlapJointMass P Q ab else 0)=_
  rw [Fintype.sum_prod_type]
  have he (a : A) : (∑ x,if x=b then overlapJointMass P Q (a,x) else 0)=overlapJointMass P Q (a,b) := by
    rw [←sum_filter]
    have hs : (univ : Finset A).filter (fun x=>x=b)={b} := by ext x; simp
    rw [hs,sum_singleton]
  simp only [he,overlap_joint_col]

theorem overlap_joint_disagreement (P Q : FiniteLaw A) :
    probability (overlapJoint P Q) (fun a=>a.1≠a.2)=halfMassL1 P Q := by
  classical
  let J := overlapJoint P Q
  have hTotal : (∑ a,if a.1=a.2 then J.mass a else 0)+
      probability J (fun a=>a.1≠a.2)=1 := by
    unfold probability
    rw [←sum_add_distrib,←J.total]
    exact sum_congr rfl fun a _=>by by_cases h : a.1=a.2 <;> simp [h]
  have hDiag a : J.mass (a,a)=overlapAtom P Q a := by
    change overlapJointMass P Q (a,a)=_
    by_cases he : P.mass a≤Q.mass a
    · simp [overlapJointMass,overlapAtom,min_eq_left he]
    · simp [overlapJointMass,overlapAtom,min_eq_right (le_of_lt (lt_of_not_ge he))]
  have he : (∑ ab : A×A,if ab.1=ab.2 then J.mass ab else 0)=∑ a,overlapAtom P Q a := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    rw [sum_eq_single a]
    · simp [hDiag a]
    · intro b _ h
      exact ite_eq_right h.symm
    · simp
  rw [he] at hTotal
  rw [←overlap_debt_eq_halfMassL1]
  change probability J (fun a=>a.1≠a.2)=1-∑ a,overlapAtom P Q a
  linarith only [hTotal]

#print axioms overlap_joint_disagreement
end
end JSP960.CriticalQuery.Predictable
