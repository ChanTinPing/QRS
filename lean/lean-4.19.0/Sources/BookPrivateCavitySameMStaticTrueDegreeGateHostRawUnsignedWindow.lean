module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostUnsignedCurvature
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset Set Filter JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical Topology BigOperators
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

set_option maxHeartbeats 500000 in
theorem degree_gate_native_tape_unsigned_window (C : Catalog (E:=E) (T:=T))
    (M : T→C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : ∀ τ,Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 (M τ)))
    (e : E) (h s Ξ m M₁ M₂ R : ℝ) (hh : 0<h) (hs : s∈Ioo 0 (degreeGateNormHorizon h))
    (hΞ : 0≤Ξ) (hm : 0≤m) :
    let J := fun τ=>C.degreeGateNativeTapeJet τ (M τ) e (degreeGateTime h s)
    let Z := fun τ=>C.degreeGateParameterClampedLog (M τ) h s s e
    let k := fun τ=>if τ∈C.offers e then (1:ℝ) else 0
    (∀ τ a,a∈Icc (0:ℝ) 1→Real.exp ((Z τ).v a)≤Ξ)→
    (∀ τ a,a∈Icc (0:ℝ) 1→|(Z τ).d a|≤m)→
    (∀ a∈Icc (0:ℝ) 1,(∑ τ,|(Z τ).d a|)≤M₁ ∧ (∑ τ,|(Z τ).dd a|)≤M₂)→
    (∑ τ,k τ)≤R→
    ∀ a∈Icc (0:ℝ) 1,|∑ τ,(J τ).dd a|≤Real.exp (-s)*(Ξ*(M₂+m*M₁+2*m*R)) := by
  intro J Z k hZ hOrd hMix hR a ha
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have heq (τ : T) : (J τ).dd a=(degreeGateSignedRootJet (k τ) s (Z τ)).dd a :=
    (degree_gate_native_tape_jet_is_normalized_exp C τ (M τ) (hM τ) e h s s hh hs.1.le hs.2
      ⟨hs.1.le,le_rfl⟩).2.2.1 ha
  simp_rw [heq]
  exact degree_gate_root_jet_mixed_second_abs univ Z k s a Ξ m M₁ M₂ R ha.1 hΞ hm
    (fun τ _=>by unfold k; split_ifs <;> simp [ha.2]) hR (fun τ _=>hZ τ a ha)
    (fun τ _=>hOrd τ a ha) (hMix a ha).1 (hMix a ha).2

end
end JSP960.BookPrivateCavity
