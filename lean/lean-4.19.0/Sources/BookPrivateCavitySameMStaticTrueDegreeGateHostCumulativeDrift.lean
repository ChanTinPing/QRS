module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostVertexJumpBudget
public import BookPrivateCavitySameMStaticTrueDegreeGateHostDriftTimeCauchy
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped BigOperators Classical
noncomputable section

theorem degree_gate_energy_eq_zero_pointwise {V : Type*} [Fintype V] (x : V→ℝ)
    (h : degreeGateVectorSq x≤0) : x=0 := by
  funext v
  have H := single_le_sum (f:=fun v : V=>(x v)^2) (fun _ _=>sq_nonneg _) (mem_univ v)
  change x v=0
  by_contra hne
  exact (not_lt_of_ge (H.trans h)) (sq_pos_of_ne_zero hne)

theorem degree_gate_drift_energy_accumulate {V : Type*} [Fintype V]
    (x y : V→ℝ) (S b c : ℝ) (hS : 0≤S) (hb : 0<b) (hC : 0≤c)
    (hx : degreeGateVectorSq x≤S*c) :
    degreeGateVectorSq (fun v=>x v+y v)≤(S+b)*(c+degreeGateVectorSq y/b) := by
  by_cases hS0 : S=0
  · subst S
    have h := degree_gate_energy_eq_zero_pointwise x (by simpa using hx)
    simp_rw [h,Pi.zero_apply,zero_add]
    have hb0 : 0≤b*c := mul_nonneg hb.le hC
    rw [show b*(c+degreeGateVectorSq y/b)=degreeGateVectorSq y+b*c by field_simp [hb.ne']; ring]
    exact le_add_of_nonneg_right hb0
  · have hSp : 0<S := lt_of_le_of_ne hS (Ne.symm hS0)
    have hP (v : V) : (x v+y v)^2≤(S+b)*((x v)^2/S+(y v)^2/b) := by
      have H : 0≤(b*x v-S*y v)^2/(S*b) := div_nonneg (sq_nonneg _) (mul_nonneg hS hb.le)
      have hEq : (b*x v-S*y v)^2/(S*b)=
          (S+b)*((x v)^2/S+(y v)^2/b)-(x v+y v)^2 := by
        field_simp [hS0,hb.ne']
        ring
      rwa [hEq,sub_nonneg] at H
    have hX : degreeGateVectorSq x/S≤c := (div_le_iff₀ hSp).mpr (hx.trans_eq (mul_comm _ _))
    unfold degreeGateVectorSq at hX ⊢
    refine (sum_le_sum (fun v _=>hP v)).trans ?_
    rw [←mul_sum, sum_add_distrib, ←sum_div, ←sum_div]
    exact mul_le_mul_of_nonneg_left (add_le_add_right hX _) (add_nonneg hS hb.le)

theorem degree_gate_energy_three_sum {V : Type*} [Fintype V] (x y z : V→ℝ) :
    degreeGateVectorSq (fun v=>x v+y v+z v)≤3*(degreeGateVectorSq x+degreeGateVectorSq y+degreeGateVectorSq z) := by
  unfold degreeGateVectorSq
  simp only [mul_add,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro v _
  nlinarith only [sq_nonneg (x v-y v),sq_nonneg (x v-z v),sq_nonneg (y v-z v)]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
