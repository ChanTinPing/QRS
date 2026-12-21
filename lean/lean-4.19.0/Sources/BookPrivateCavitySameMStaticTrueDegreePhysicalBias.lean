module

public import BookPrivateCavitySameMC4PhysicalBias
public import BookPrivateCavitySameMStaticPhysicalRatio
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped BigOperators Topology
open Filter
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def degreeEnergy (A : V→V→Bool) : ℝ :=
  ∑ u,(degreeDelta A (((Fintype.card V:ℝ)-1)*observedDensity A) u)^2

theorem degreeEnergy_abs_bias_bound (A : V→V→Bool)
    (hZ : ∀ v,A v v=false) (hS : ∀ u v,A u v=A v u) (hT : noTriple A) (hn : 2≤Fintype.card V)
    (op Δ K : ℝ) (hop : 0≤op)
    (h : let p := observedDensity A
      let D := ((Fintype.card V:ℝ)-1)*p
      1≤D ∧ 0≤p ∧ p≤1 ∧ D*p≤K ∧ (∀ u,observedDegree A u≤Δ) ∧
      (∑ u,(centeredDegreeApply A p D u)^2)≤op^2*degreeEnergy A) :
    let D := ((Fintype.card V:ℝ)-1)*observedDensity A
    |physicalC4BridgeBias A|≤
      ((D+5)*op+(op^2+Δ)/2+(D+5*K+23))*degreeEnergy A+
      (Fintype.card V:ℝ)*(K+30)*D^2 := by
  let p := observedDensity A
  let D := ((Fintype.card V:ℝ)-1)*p
  let U := degreeEnergy A
  change 1≤D ∧ 0≤p ∧ p≤1 ∧ D*p≤K ∧ (∀ u,observedDegree A u≤Δ) ∧
    (∑ u,(centeredDegreeApply A p D u)^2)≤op^2*(∑ u,(degreeDelta A D u)^2) at h
  obtain ⟨hD,hp0,hp1,hK,hΔ,hOp⟩ := h
  obtain ⟨hQ,hR⟩ := centeredDegree_spectral_pair A p D op Δ hS
    (observedDegree_centered_zero A hn) hop hΔ hOp
  have hb := physical_color_C4_exact_cancellation A hZ hS hT hn
  change physicalC4BridgeBias A=c4StaticBias (Fintype.card V:ℝ) p D U
    (degreeQuad A D) (degreeRemainder A D) at hb
  change |physicalC4BridgeBias A|≤((D+5)*op+(op^2+Δ)/2+(D+5*K+23))*U+
    (Fintype.card V:ℝ)*(K+30)*D^2
  rw [hb]
  have hU0 : 0≤U := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hB := c4StaticBias_abs_bound (Fintype.card V:ℝ) p D U (degreeQuad A D) (degreeRemainder A D) K (by positivity) hD hp0 hp1 hK hU0
  have hQt := mul_le_mul_of_nonneg_left hQ (by linarith : 0≤D+5)
  change |degreeRemainder A D|≤(op^2+Δ)*U/2 at hR
  change (D+5)*|degreeQuad A D|≤(D+5)*(op*U) at hQt
  linarith only [hB,hQt,hR]

omit [DecidableEq V] in
theorem degreeEnergy_min_center (A : V→V→Bool) (hn : 2≤Fintype.card V) (m : ℝ) :
    degreeEnergy A≤∑ u,(observedDegree A u-m)^2 := by
  let D := ((Fintype.card V:ℝ)-1)*observedDensity A
  have hD : (∑ u,degreeDelta A D u)=0 := observedDegree_centered_zero A hn
  have hEq : (∑ u,(observedDegree A u-m)^2)=degreeEnergy A+(Fintype.card V:ℝ)*(D-m)^2 := by
    change (∑ u,(observedDegree A u-m)^2)=(∑ u,(degreeDelta A D u)^2)+_
    let f (u : V) := degreeDelta A D u
    have hf (u : V) : (observedDegree A u-m)^2=(f u)^2+2*(D-m)*f u+(D-m)^2 := by
      unfold f degreeDelta
      ring
    simp_rw [hf]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
    change _ + (2*(D-m))*(∑ u,degreeDelta A D u)+_ = _
    rw [hD]
    simp [f]
  rw [hEq]
  exact le_add_of_nonneg_right (by positivity)

omit [DecidableEq V] in
theorem degreeEnergy_from_predictor (A : V→V→Bool) (hn : 2≤Fintype.card V)
    (B : V→ℝ) (m : ℝ) :
    degreeEnergy A≤2*(∑ u,(observedDegree A u-B u)^2)+2*(∑ u,(B u-m)^2) := by
  refine (degreeEnergy_min_center A hn m).trans ?_
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun u _=>?_ )
  nlinarith only [sq_nonneg ((observedDegree A u-B u)-(B u-m))]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
