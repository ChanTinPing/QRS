module

public import BookPrivateCavitySameMStaticOneSidedBias
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Finset
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def degreeDirectionalEnergy (A : V→V→Bool) (D : ℝ) : ℝ :=
  ∑ v,(degreeApply A D v)^2

omit [DecidableEq V] in
theorem degreeQuad_sq_le_directional (A : V→V→Bool) (D : ℝ) (hs : ∀ u v,A u v=A v u) :
    (degreeQuad A D)^2 ≤ (∑ v,(degreeDelta A D v)^2)*degreeDirectionalEnergy A D := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (degreeDelta A D) (degreeApply A D)
  rw [degreeApply_centered_cov A D hs] at h
  simpa only [degreeDirectionalEnergy] using h

omit [DecidableEq V] in
theorem degreeRemainder_le_directional (A : V→V→Bool) (D : ℝ) :
    degreeRemainder A D ≤ degreeDirectionalEnergy A D/2 := by
  unfold degreeRemainder degreeDirectionalEnergy
  rw [sum_sub_distrib]
  have hd : 0≤∑ z,degreeApplySq A D z := sum_nonneg fun z _ => by
    unfold degreeApplySq
    exact sum_nonneg fun x _ => mul_nonneg
      (by unfold edgeWeight; split <;> norm_num) (sq_nonneg _)
  linarith

/-- One direction, not an operator bound: (U H≤b²) and (H≤2c)
control both dangerous signed terms. -/
theorem c4_lower_bias_of_directional_budget (A : V→V→Bool)
    (hz : ∀ v,A v v=false) (hs : ∀ u v,A u v=A v u) (ht : noTriple A)
    (hn : 2≤Fintype.card V) (K b c : ℝ) (hb : 0≤b)
    (h : let p := observedDensity A
      let D := ((Fintype.card V:ℝ)-1)*p
      1≤D ∧ 0≤p ∧ p≤1 ∧ D*p≤K ∧ 0≤D-4*p+1 ∧
      DegreeEnergy.degreeEnergy A*degreeDirectionalEnergy A D≤b^2 ∧
      degreeDirectionalEnergy A D≤2*c) :
    let n : ℝ := Fintype.card V
    let p := observedDensity A
    let D := (n-1)*p
    (-(D-4*p+1)*b-c-(D+5*K+23)*DegreeEnergy.degreeEnergy A-n*(K+30)*D^2) ≤
      physicalC4BridgeBias A := by
  obtain ⟨hD,hp,hp1,hK,hC,hUH,hH⟩ := h
  apply c4_lower_bias_of_signed_degree_bounds A hz hs ht hn K b c
  refine ⟨hD,hp,hp1,hK,hC,?_,?_⟩
  · have hh := (degreeQuad_sq_le_directional A _ hs).trans hUH
    exact (abs_le.mp (by simpa only [abs_of_nonneg hb] using (sq_le_sq.mp hh))).1
  · have hh := degreeRemainder_le_directional A (((Fintype.card V:ℝ)-1)*observedDensity A)
    linarith only [hh,hH]

omit [DecidableEq V] in
/-- The directional score is the exactly measurable discrepancy in the number
of length-two walks out of a vertex, allowing walks back to that vertex. -/
theorem degreeApply_two_walk_discrepancy (A : V→V→Bool) (hs : ∀ u v,A u v=A v u)
    (D : ℝ) (v : V) :
    degreeApply A D v=(∑ u,edgeWeight A v u*observedDegree A u)-D*observedDegree A v := by
  unfold degreeApply degreeDelta
  simp_rw [mul_sub,sum_sub_distrib,←sum_mul,show ∀ u,edgeWeight A u v=edgeWeight A v u from
    fun u=>by unfold edgeWeight; rw [hs u v]]
  unfold observedDegree edgeWeight
  ring

#print axioms c4_lower_bias_of_directional_budget
#print axioms degreeApply_two_walk_discrepancy
end
end JSP960.BookPrivateCavity.SameM
