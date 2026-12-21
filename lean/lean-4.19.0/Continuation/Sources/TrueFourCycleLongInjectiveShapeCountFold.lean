module

public import TrueFourCycleLongInjectiveActualShapeRoster
public import TrueFourCycleLongInjectivePhysicalFrameSandwich
public import TrueFourCycleLongInjectiveActualCellPhase
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle
open scoped Classical BigOperators
noncomputable section

/-- Fixed-shape count once the actual original carrier is reindexed.
There are six physical roles *per* true last-birth trunk. Errors
add linearly at first order, including the cross term; no exponential
factor in a or b is introduced here. -/
theorem longInjective_shape_count_fold
    {R V : Type*} [DecidableEq R] [DecidableEq V]
    (trunk : Finset R) (roles : R→Finset V)
    (counts : R→V→ℝ) (A B ε δ : ℝ)
    (_hA : 0≤A) (hB : 0≤B) (_hε : 0≤ε) (hδ : 0≤δ)
    (hTrunk : |(trunk.card:ℝ)-A|≤ε*A)
    (hRoles : ∀ t∈trunk,(roles t).card=6)
    (hFrame : ∀ t∈trunk,∀ v∈roles t,|counts t v-B|≤δ*B) :
    |(∑ t∈trunk,∑ v∈roles t,counts t v)-6*A*B|≤
      (ε+δ*(1+ε))*(6*A*B) := by
  have H : (trunk.card:ℝ)≤(1+ε)*A := by
    have H := (abs_le.mp hTrunk).2
    nlinarith
  have H₀ : (∑ t∈trunk,∑ _v∈roles t,B)=6*(trunk.card:ℝ)*B := by
    calc
      _ = ∑ _t∈trunk,6*B := by
        apply sum_congr rfl
        intro t ht
        simp [Finset.sum_const,nsmul_eq_mul,hRoles t ht]
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]; ring
  let C := ∑ t∈trunk,∑ v∈roles t,counts t v
  have hV : |C-6*(trunk.card:ℝ)*B|≤(trunk.card:ℝ)*(6*(δ*B)) := by
    rw [←H₀]
    simp only [C,←sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ t∈trunk,∑ _v∈roles t,δ*B := by
        exact sum_le_sum (fun t ht=>(abs_sum_le_sum_abs _ _).trans
          (sum_le_sum (fun v hv=>hFrame t ht v hv)))
      _ = _ := by
        have hC (t : R) (ht : t∈trunk) : (∑ _v∈roles t,δ*B)=6*(δ*B) := by
          simp [Finset.sum_const,nsmul_eq_mul,hRoles t ht]
        rw [sum_congr rfl hC]
        simp [Finset.sum_const,nsmul_eq_mul]
  have hT : |6*(trunk.card:ℝ)*B-6*A*B|≤6*B*(ε*A) := by
    rw [show 6*(trunk.card:ℝ)*B-6*A*B=6*B*((trunk.card:ℝ)-A) by ring,abs_mul,
      abs_of_nonneg (by positivity : 0≤6*B)]
    exact mul_le_mul_of_nonneg_left hTrunk (by positivity)
  change |C-6*A*B|≤_
  rw [show C-6*A*B=(C-6*(trunk.card:ℝ)*B)+(6*(trunk.card:ℝ)*B-6*A*B) by ring]
  refine (abs_add_le _ _).trans ((add_le_add (hV.trans (mul_le_mul_of_nonneg_right H (by positivity : (0:ℝ) ≤ 6*(δ*B)))) hT).trans_eq (by ring))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
