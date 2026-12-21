module

public import TerminalDegreeLateEnergyPortableMovingRows
public import RemovalTerminalLawEarlyTrackingBFLRoleCodegreeCorridor
public import BookPrivateCavitySameMStaticTrueDegreeGateHostMovingBaselineNumbers
public import TrueFourCycleIndependentOffPortableMovingBaseline
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set NormedSpace
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut
open scoped Classical Topology BigOperators
noncomputable section

/-- The live and nonlive pairs have the very same moving budget. No
independent approximation of the paired labels is taken. -/
theorem off_portable_local_all_pair_row {N M i : ℕ} {η γ : ℝ} (G : Graph)
    (hN : 12≤N) (hM : 3≤M) (hη : 0≤η) (hη1 : η≤1/2) (hMcut : 1/(M:ℝ)≤η)
    (hG : portableBFLBeforeStrips η N M γ i G) :
    ∀ u v : Fin N, u≠v →
      |((allPairWedges (physicalCompleteOffers N) G (canonicalEdge u.val v.val)).card:ℝ)
        - sharedBFLD N i| ≤
      bflSignedWeight M 1 0*sharedBFLζ N M γ i*sharedBFLD N i := by
  let z : TrackingState := ⟨G,i,fun _ =>0,fun _ =>0⟩
  have hp := portableBFL_density_ceil hN hG.1 hη hη1 hMcut
  have hp' : 0<sharedBFLp N i := (Real.rpow_pos_of_pos
    (by exact_mod_cast (show 0<N by omega)) _).trans_le hp
  have hζ := (portableBFL_zeta_bound (γ:=γ) hN hG.1 hη hη1 hMcut).1
  intro u v huv
  have h := bflRole_actual_pairs_before_exit hM (sharedBFLp N) (sharedBFLζ N M γ)
    z u v huv (physicalCompleteOffers N) (fun _=>mem_physicalCompleteOffers)
    (fun e he=>(hG.2.1.2.2 e he).1) hp' hζ hG.2.2
  simpa only [z,sharedBFLD] using h

#print axioms off_portable_local_all_pair_row
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
