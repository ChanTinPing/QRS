module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedRootPhysicalWindow
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedRootWeightedClosure
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset Set Filter JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical Topology BigOperators
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

set_option maxHeartbeats 800000 in
theorem degree_gate_native_root_signed_envelope (C : Catalog (E:=E) (T:=T))
    (M : T→C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : ∀ τ,Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 (M τ)))
    (e : E) (h K ζ : ℝ) (hh : 0<h) (hK : 1≤K) (hζ : 1/h≤ζ) :
    let H := degreeGateNormHorizon h
    let J := fun τ s=>C.degreeGateNativeTapeJet τ (M τ) e (degreeGateTime h s)
    let Z := fun τ s=>C.degreeGateParameterClampedLog (M τ) h s s e
    let k := fun τ=>if τ∈C.offers e then (1:ℝ) else 0
    (∑ τ,k τ)≤2*h →
    (∀ s∈Set.Ioo 0 H,∀ a∈Set.Icc (0:ℝ) 1,∀ τ,Real.exp ((Z τ s).v a)≤Real.exp 1) →
    (∀ s∈Set.Ioo 0 H, |(∑ τ,(Z τ s).dd 0)+2*s^2|≤3000*K^11*ζ ∧
      |(∑ τ,((Z τ s).d 0)^2)-2*s^2|≤100*K^9*ζ ∧ |∑ τ,k τ*(Z τ s).d 0|≤42*K^5*ζ) →
    (∀ s∈Set.Ioo 0 H,∀ a∈Set.Icc (0:ℝ) 1,∀ τ,|(Z τ s).d a|≤K/h ∧ |(Z τ s).dd a|≤K/h^2) →
    (∀ s∈Set.Ioo 0 H,∀ a∈Set.Icc (0:ℝ) 1,
      (∑ τ,|(Z τ s).d a|)≤K*h ∧ (∑ τ,|(Z τ s).dd a|)≤K ∧ (∑ τ,|(Z τ s).ddd a|)≤K/h) →
    ∀ a∈Set.Icc (0:ℝ) 1,|∑ τ,(J τ H).dd a|≤Real.exp (-H)*(Real.exp 1*(3300*K^11*ζ)) := by
  intro H J Z k hCount hBase hZero hOrd hMix
  have hk : 0≤K := zero_le_one.trans hK
  have hz : 0≤ζ := (one_div_pos.mpr hh).le.trans hζ
  have hPow (j : ℕ) (hj : j≤11) : K^j*ζ≤K^11*ζ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK hj) hz
  have hZero' : 3000*K^11*ζ+100*K^9*ζ+2*(42*K^5*ζ)≤3200*K^11*ζ := by
    nlinarith only [hPow 9 (by decide),hPow 5 (by decide),show 0≤K^11*ζ by positivity]
  have hCoeff : K/h+3*(K/h)*K+(K/h)^2*(K*h)+3*(K/h^2+(K/h)^2)*(2*h)≤17*K^11*ζ := by
    have hEq : K/h+3*(K/h)*K+(K/h)^2*(K*h)+3*(K/h^2+(K/h)^2)*(2*h)=(7*K+9*K^2+K^3)/h := by
      field_simp; ring
    rw [hEq,div_eq_mul_one_div]
    refine (mul_le_mul_of_nonneg_left hζ (by positivity)).trans ?_
    nlinarith only [hPow 1 (by decide),hPow 2 (by decide),hPow 3 (by decide)]
  have hStep (s : ℝ) (hs : s∈Set.Ioo 0 H) :=
    degree_gate_native_tape_normalized_signed_window C M hM e h s s (Real.exp 1)
      (3000*K^11*ζ) (100*K^9*ζ) (42*K^5*ζ) (K/h) (K/h^2) (K*h) K (K/h) (2*h)
      hh hs.1.le hs.2 ⟨hs.1.le,le_rfl⟩ (Real.exp_nonneg _) (by positivity) (by positivity)
      (fun τ a ha=>hBase s hs a ha τ) (hZero s hs).1 (hZero s hs).2.1 (hZero s hs).2.2
      (hOrd s hs) (hMix s hs) hCount
  have hZero'' (s : ℝ) (hs : s∈Set.Ioo 0 H) :
      |∑ τ,(J τ s).dd 0|≤Real.exp (-s)*(Real.exp 1*(3200*K^11*ζ)) :=
    (hStep s hs).1.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hZero' (Real.exp_nonneg _)) (Real.exp_nonneg _))
  have hThird (s : ℝ) (hs : s∈Set.Ioo 0 H) (a : ℝ) (ha : a∈Set.Icc 0 1) :
      (∑ τ,|(J τ s).ddd a|)≤Real.exp (-s)*(Real.exp 1*(17*K^11*ζ)) :=
    ((hStep s hs).2 a ha).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hCoeff (Real.exp_nonneg _)) (Real.exp_nonneg _))
  intro a ha
  have Hroot := degree_gate_native_tape_weighted_closed_signed_bound C M hM e h
    (Real.exp 1*(3200*K^11*ζ)) (Real.exp 1*(17*K^11*ζ)) hh (by positivity) hZero'' hThird a ha
  refine Hroot.trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  have hv : 0≤K^11*ζ := by positivity
  nlinarith only [mul_nonneg hv (Real.exp_nonneg 1)]

end
end JSP960.BookPrivateCavity
