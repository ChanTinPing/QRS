module

public import TrueFourCycleFreshShortMovingDegreeResidual
public import TerminalDegreeLateEnergyPortableMovingRows
public import TrueFourCycleIndependentOffSameCutStoppedGate
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Filter JSP960.TerminalDegreeAdaptive
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.AllPairPool
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Classical Topology BigOperators
noncomputable section

theorem off_fresh_short_native_all_pair_gram_moving
    (N i : ℕ) (G : Graph) (hN : 12≤N) (hG : offDeepWheelGood N i G) :
    let h := sharedBFLD N i
    let ζ := bflSignedWeight offDeepM 1 0*sharedBFLζ N offDeepM offDeepGamma i
    ∀ x y : Fin N,x≠y→|signedSquare (prefixAdjacency G) x y-h|≤ζ*h := by
  intro h ζ x y hxy
  let z : TrackingState := ⟨G,i,fun _=>0,fun _=>0⟩
  have hS := hG.1.2
  have hOK : physicalCompleteStateOK N z := hS.2.1
  have hN₀ : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hEta : 0≤offDeepEta := by norm_num [offDeepEta]
  have hThin : offDeepEta≤1/2 := by norm_num [offDeepEta]
  have hM : 3≤offDeepM := by norm_num [offDeepM]
  have hMC : 1/(offDeepM:ℝ)≤offDeepEta := by norm_num [offDeepEta,offDeepM]
  have hP : 0<sharedBFLp N i :=
    (Real.rpow_pos_of_pos hN₀ _).trans_le (portableBFL_density_ceil hN hS.1 hEta hThin hMC)
  have hZ := (portableBFL_zeta_bound (γ:=offDeepGamma) hN hS.1 hEta hThin hMC).1
  have h := bflRole_actual_pairs_before_exit hM (sharedBFLp N) (sharedBFLζ N offDeepM offDeepGamma)
    z x y hxy (physicalCompleteOffers N) (fun _=>mem_physicalCompleteOffers)
      (fun u hu=>(hOK.2.2 u hu).1) hP hZ hS.2.2
  rw [prefixAdjacency_square G hxy]
  exact h

/-- Relative degree at the genuinely moving width, centered initially
by its exact host average. No global-coarse exponent is substituted. -/
theorem off_fresh_short_native_degrees_moving
    (N i : ℕ) (G : Graph) (hN : 12≤N) (hG : offDeepWheelGood N i G) :
    let h := sharedBFLD N i
    let ζ := bflSignedWeight offDeepM 1 0*sharedBFLζ N offDeepM offDeepGamma i
    let d := offFreshAdjRow (prefixAdjacency G)
    let bar := (∑ y,d y)/(N:ℝ)
    0<h → 0≤ζ → ζ+1/h≤1/4 →
    ∀ x : Fin N,|d x-bar|≤(3*ζ+2/h)*bar := by
  intro h ζ d bar hh hz hS x
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  have hA (u v : Fin N) : 0≤prefixAdjacency G u v ∧ prefixAdjacency G u v≤1 := by
    unfold prefixAdjacency
    split <;> norm_num
  have hDiag (u : Fin N) : signedSquare (prefixAdjacency G) u u=d u := by
    unfold signedSquare d offFreshAdjRow
    apply Finset.sum_congr rfl
    intro v _
    rw [prefixAdjacency_symm G v u]
    unfold prefixAdjacency
    split <;> norm_num
  simpa only [Fintype.card_fin] using
    off_fresh_moving_degree_from_all_pair_errors (prefixAdjacency G) h ζ hh hz hS
      hA hDiag (off_fresh_short_native_all_pair_gram_moving N i G hN hG) x

end
end JSP960.TrueFourCycle
