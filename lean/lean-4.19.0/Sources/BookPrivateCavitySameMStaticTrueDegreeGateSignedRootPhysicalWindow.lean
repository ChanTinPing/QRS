module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedRootWeightedClosure
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedZeroBaseline
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Filter Finset JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Topology BigOperators Classical
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

set_option maxHeartbeats 800000 in
theorem degree_gate_native_tape_normalized_signed_window (C : Catalog (E:=E) (T:=T))
    (M : T→C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : ∀ τ,Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 (M τ)))
    (e : E) (h S s Ξ E₁ E₂ E₃ m₁ m₂ M₁ M₂ M₃ R : ℝ)
    (hh : 0<h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h) (hs : s∈Icc 0 S)
    (hΞ : 0≤Ξ) (hm₁ : 0≤m₁) (hm₂ : 0≤m₂) :
    let J := fun τ=>C.degreeGateNativeTapeJet τ (M τ) e (degreeGateTime h s)
    let Z := fun τ=>C.degreeGateParameterClampedLog (M τ) h S s e
    let k := fun τ=>if τ∈C.offers e then (1:ℝ) else 0
    (∀ τ a,a∈Icc (0:ℝ) 1→Real.exp ((Z τ).v a)≤Ξ)→
    |(∑ τ,(Z τ).dd 0)+2*s^2|≤E₁→
    |(∑ τ,((Z τ).d 0)^2)-2*s^2|≤E₂→
    |∑ τ,k τ*(Z τ).d 0|≤E₃→
    (∀ a∈Icc (0:ℝ) 1,∀ τ, |(Z τ).d a|≤m₁ ∧ |(Z τ).dd a|≤m₂)→
    (∀ a∈Icc (0:ℝ) 1,(∑ τ,|(Z τ).d a|)≤M₁ ∧ (∑ τ,|(Z τ).dd a|)≤M₂ ∧ (∑ τ,|(Z τ).ddd a|)≤M₃)→
    (∑ τ,k τ)≤R→
    |∑ τ,(J τ).dd 0|≤Real.exp (-s)*(Ξ*(E₁+E₂+2*E₃)) ∧
    ∀ a∈Icc (0:ℝ) 1,(∑ τ,|(J τ).ddd a|)≤Real.exp (-s)*(Ξ*(M₃+3*m₁*M₂+m₁^2*M₁+3*(m₂+m₁^2)*R)) := by
  intro J Z k hZ hP hSq hRestrict hOrd hMix hR
  have hZero : (0:ℝ)∈Set.Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hId (τ : T) := degree_gate_native_tape_jet_is_normalized_exp C τ (M τ) (hM τ) e h S s hh hS hCut hs
  refine ⟨?_,?_⟩
  · by_cases hT : Nonempty T
    · let τ₀ := Classical.choice hT
      let ℓ := (Z τ₀).v 0
      have hBase (τ : T) (_ : τ∈(univ:Finset T)) : (Z τ).v 0=ℓ :=
        (degree_gate_parameter_clamped_zero_type_independent C τ τ₀ (M τ) (M τ₀)
          (hM τ) (hM τ₀) h S s hh hS hCut).2 e
      have H := degree_gate_signed_root_jet_zero_sum univ Z k s ℓ E₁ E₂ E₃ _ hBase rfl hP hSq hRestrict
      have hAt (τ : T) : (J τ).dd 0=(degreeGateSignedRootJet (k τ) s (Z τ)).dd 0 := (hId τ).2.2.1 hZero
      simp_rw [hAt]
      have hNon : 0≤E₁+E₂+2*E₃ := by
        linarith only [(abs_nonneg _).trans hP,(abs_nonneg _).trans hSq,(abs_nonneg _).trans hRestrict]
      rw [Real.exp_add] at H
      rw [←mul_assoc]
      exact H.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hZ τ₀ 0 hZero) (Real.exp_nonneg _)) hNon)
    · letI : IsEmpty T := not_nonempty_iff.mp hT
      have hNon : 0≤E₁+E₂+2*E₃ := by
        linarith only [(abs_nonneg _).trans hP,(abs_nonneg _).trans hSq,(abs_nonneg _).trans hRestrict]
      simp only [univ_eq_empty,sum_empty,abs_zero]
      positivity
  · intro a ha
    have hAt (τ : T) : (J τ).ddd a=(degreeGateSignedRootJet (k τ) s (Z τ)).ddd a := (hId τ).2.2.2 ha
    simp_rw [hAt]
    have hK (τ : T) (_ : τ∈(univ:Finset T)) : 0≤k τ ∧ a*k τ≤1 := by
      dsimp only [k]
      split_ifs <;> simp [ha.2]
    have H := degree_gate_signed_root_jet_mixed_third univ Z k s a (Real.exp (-s)*Ξ) m₁ m₂ M₁ M₂ M₃ R
      ha.1 (by positivity) hm₁ hm₂ hK hR
      (fun τ _=>by rw [Real.exp_add]; exact mul_le_mul_of_nonneg_left (hZ τ a ha) (Real.exp_nonneg _))
      (fun τ _=>(hOrd a ha τ).1) (fun τ _=>(hOrd a ha τ).2)
      (hMix a ha).1 (hMix a ha).2.1 (hMix a ha).2.2
    exact H.trans_eq (by ring)

end
end JSP960.BookPrivateCavity
