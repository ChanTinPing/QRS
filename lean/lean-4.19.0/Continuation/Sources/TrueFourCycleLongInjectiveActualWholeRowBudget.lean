module

public import TrueFourCycleLongInjectiveActualWholeRow
public import TrueFourCycleLongInjectiveActualPhaseBandFold
public import TrueFourCycleLongInjectiveActualCellAssemble
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- All retained length configurations are summed *with sign*, on
the original doubled one-orientation row. The factor 2 is therefore
not available again at the whole-step splice. -/
theorem longInjective_actual_whole_row_budget
    (N d B L J : ℕ) (G : Graph) (base : Offer) (e : CutEdge G)
    (hS : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G))
    (hL : L≤J) (hBJ : B≤J+1) (dial : ℝ)
    (h Deg ε δ : ℝ) (hh : 0<h) (hDeg : 0<Deg)
    (hε : 0≤ε) (hε1 : ε≤1) (hδ : 0≤δ) :
    let S := degreeGateNormHorizon h
    let α := (6*h/Deg)*degreeGateModelQ h 1
    (1/2:ℝ)^(J+1)*Real.exp (4*S)≤ε →
    (1/2:ℝ)^(J+1)*Real.exp (2*S)≤ε →
    (∀ k≤J,B≤k→∀ a≤J,∀ b≤J,(L<a∨L<b)→k+1+a+b≤J→
      let A := longInjectiveActualAllTypeShape N d k B L J a b G base e hS
      let P := longInjectiveSignedPhaseAtom S k a b
      |(∑ z∈A,degreeGateNativeMarkedCoefficient N d G 1 dial z)-α*P|≤δ*|α*P|) →
    |2*(offShortActualOneOrientedRow N d B J J G base e hS dial-
        offShortActualOneOrientedRow N d B L J G base e hS dial)|≤
      α*(S*(1+ε+(B:ℝ)*(1+2*S)^B)*(longInjectivePhaseBudget L S+6*ε)
         +(1/2:ℝ)^J*((2*S)*Real.exp (4*S))+δ*(S*Real.exp (2*S))) := by
  intro S α hK hJ hCell
  have hS0 := (degree_gate_normal_horizon_pos h hh).le
  have hα : 0≤α := by
    unfold α degreeGateModelQ
    positivity
  rw [longInjective_actual_whole_row_exact N d B L J G base e hS he hL dial]
  let F (k a b : ℕ) := ∑ z∈longInjectiveActualAllTypeShape N d k B L J a b G base e hS,
    degreeGateNativeMarkedCoefficient N d G 1 dial z
  have hCell' (k : ℕ) (hk : k≤J) (hkB : B≤k) (a : ℕ) (ha : a≤J) (b : ℕ) (hb : b≤J)
      (hOut : L<a∨L<b) (hTot : k+1+a+b≤J) :
      |F k a b-α*longInjectiveSignedPhaseAtom S k a b|≤δ*α*|longInjectiveSignedPhaseAtom S k a b| := by
    have H := hCell k hk hkB a ha b hb hOut hTot
    dsimp only at H
    rw [abs_mul,abs_of_nonneg hα] at H
    rw [mul_assoc δ α]
    exact H
  by_cases hB : B=0
  · subst B
    simp only [Nat.zero_le,true_and]
    have H := longInjective_actual_phase_fold S hS0 J J L J hL α ε δ hα hε hε1 hδ hK hJ F
      (fun k hk a ha b hb hOut hTot=>hCell' k hk (Nat.zero_le _) a ha b hb hOut hTot)
    refine H.trans (mul_le_mul_of_nonneg_left (add_le_add_right
      (add_le_add_right ?_ _) _) hα)
    have hB0 : (0:ℝ)=((0:ℕ):ℝ) := by norm_num
    simp only [←hB0,pow_zero,zero_mul,add_zero]
    nlinarith only [mul_nonneg hS0 (sq_nonneg ε)]
  · have H := longInjective_actual_phase_band_fold S hS0 J J L J B hL
      (Nat.pos_of_ne_zero hB) hBJ α ε δ hα hε hε1 hδ hK hJ F hCell'
    refine H.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (add_le_add_right ?_ _) _) hα)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [hε]
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
