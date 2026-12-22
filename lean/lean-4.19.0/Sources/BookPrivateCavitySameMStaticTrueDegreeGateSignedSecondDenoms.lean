module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedBranchProfile
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_first_three_denom_profiles {T : Type*} (A : Finset T)
    (x y z : T→DegreeGateParameterJet) (a N M ρ : ℝ) (hN : 0≤N) (_hρ : 0≤ρ)
    (hBase : ∀ t∈A, |(x t).v a|≤ρ ∧ |(y t).v a|≤ρ ∧ |(z t).v a|≤ρ ∧
      (x t).v a≤1/2 ∧ (y t).v a≤1/2 ∧ (z t).v a≤1/2)
    (hSup : ∀ t∈A, |(x t).d a|≤N ∧ |(y t).d a|≤N ∧ |(z t).d a|≤N)
    (hX : ∑ t∈A,|(x t).d a|≤M) (hY : ∑ t∈A,|(y t).d a|≤M) (hZ : ∑ t∈A,|(z t).d a|≤M) :
    let d := fun t=>degreeGateLogDenomD (x t).v (x t).d a+
      degreeGateLogDenomD (y t).v (y t).d a+degreeGateLogDenomD (z t).v (z t).d a
    let q := fun t=>(x t).d a+(y t).d a+(z t).d a
    (∀ t∈A,|d t|≤6*N ∧ |d t-q t|≤6*N*ρ) ∧ (∑ t∈A,|d t|)≤6*M := by
  intro d q
  have hSupLocal (f : T→DegreeGateParameterJet) (t : T) (hV : (f t).v a≤1/2) (hD : |(f t).d a|≤N)
      (hVal : |(f t).v a|≤ρ) :
      |degreeGateLogDenomD (f t).v (f t).d a|≤2*N ∧
      |degreeGateLogDenomD (f t).v (f t).d a-(f t).d a|≤2*N*ρ := by
    have h := degree_gate_jet_denom_linear_bound _ N (f t) a hN hD hV
    refine ⟨h,?_⟩
    have hn : 1-(f t).v a≠0 := by linarith
    rw [show degreeGateLogDenomD (f t).v (f t).d a-(f t).d a=
      ((f t).d a/(1-(f t).v a))*(f t).v a by unfold degreeGateLogDenomD; field_simp; ring,
      abs_mul]
    exact mul_le_mul h hVal (abs_nonneg _) (by positivity)
  constructor
  · intro t ht
    obtain ⟨hbX,hbY,hbZ,hvx,hvy,hvz⟩ := hBase t ht
    obtain ⟨hdx,hdy,hdz⟩ := hSup t ht
    have hx := hSupLocal x t hvx hdx hbX
    have hy := hSupLocal y t hvy hdy hbY
    have hz := hSupLocal z t hvz hdz hbZ
    refine ⟨((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hx.1 hy.1)) hz.1)).trans_eq (by ring),?_⟩
    rw [show d t-q t=
      (degreeGateLogDenomD (x t).v (x t).d a-(x t).d a)+
      (degreeGateLogDenomD (y t).v (y t).d a-(y t).d a)+
      (degreeGateLogDenomD (z t).v (z t).d a-(z t).d a) by dsimp [d,q]; ring]
    exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hx.2 hy.2)) hz.2)).trans_eq (by ring)
  · have hx := degree_gate_finite_mixed_denom_first A x a N M hN
      (fun t ht=>(hBase t ht).2.2.2.1) (fun t ht=>(hSup t ht).1) hX
    have hy := degree_gate_finite_mixed_denom_first A y a N M hN
      (fun t ht=>(hBase t ht).2.2.2.2.1) (fun t ht=>(hSup t ht).2.1) hY
    have hz := degree_gate_finite_mixed_denom_first A z a N M hN
      (fun t ht=>(hBase t ht).2.2.2.2.2) (fun t ht=>(hSup t ht).2.2) hZ
    exact (degree_gate_finite_sum_abs_add A _ _ (degree_gate_finite_sum_abs_add A _ _ hx hy) hz).trans_eq (by ring)

end
end JSP960.BookPrivateCavity
