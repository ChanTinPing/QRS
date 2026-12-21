module

public import TrueFourCycleRestoreSingleAxisRoster
public import TrueFourCycleRestoreSingleGateTail
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity
open Finset Set JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM JSP960.BookSingleSurvival.PrefixMixture
open scoped Topology Classical BigOperators
noncomputable section

/-- Single occupied diagonal axis: two signed single restorations and
    a positive interaction. The chord is the same physical ac in all
    three terms. The removed bd diagonal is assigned separately. -/
def restoreHomogeneousAxisTerm (n : ℕ) (G : Graph) (a b c d : Fin n) : ℝ :=
  (restoreSingleGateActualAxis n G a b c d+restoreSingleGateActualAxis n G c d a b)+
    restoreHomogeneousDiamondAmplitude (lowerCommonD n)*restoreChordAxisCount G a b c d

def restoreHomogeneousAxisTrim (n : ℕ) (G : Graph) (a b c d : Fin n) : ℝ :=
  if edge b.val d.val∉G then restoreHomogeneousAxisTerm n G a b c d else 0

theorem restore_cycle_fold_scale {V : Type*} [Fintype V] [DecidableEq V]
    (c : ℝ) (f : V→V→V→V→ℝ) :
    cycleFold (fun a b d e=>c*f a b d e)=c*cycleFold f := by
  unfold cycleFold
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>sum_congr rfl fun d _=>
    sum_congr rfl fun e _=>?_
  by_cases h : distinctCycle a b d e <;> simp [h]

theorem restore_homogeneous_axis_literal_fold (n : ℕ) (G : Graph) :
    cycleFold (restoreHomogeneousAxisTerm n G) =
      2*cycleFold (restoreSingleGateActualAxis n G)+
        restoreDiamondCount (n:=n) G*restoreHomogeneousDiamondAmplitude (lowerCommonD n) := by
  let f := restoreSingleGateActualAxis n G
  have hRot : cycleFold (fun a b c d=>f c d a b)=cycleFold f :=
    (cycleFold_rotateF (rotateF f)).trans (cycleFold_rotateF f)
  let f' (a b c d : Fin n) := f c d a b
  let C := restoreHomogeneousDiamondAmplitude (lowerCommonD n)
  let g := restoreChordAxisCount (n:=n) G
  refine (cycleFold_add (fun a b c d=>f a b c d + f' a b c d)
    (fun a b c d=>C*g a b c d)).trans ?_
  rw [cycleFold_add f f',restore_cycle_fold_scale C g]
  have hRot' : cycleFold f' = cycleFold f := hRot
  have hG : cycleFold g = restoreDiamondCount (n:=n) G := restore_ordered_axis_count_exact G
  rw [hRot',hG]
  change cycleFold f+cycleFold f+ C*_ = 2*cycleFold f+_*C
  ring

theorem restore_homogeneous_axis_trim_exact (n : ℕ) (G : Graph) :
    cycleFold (restoreHomogeneousAxisTrim n G) =
      cycleFold (restoreHomogeneousAxisTerm n G)-
        cycleFold (fun a b c d=>if edge b.val d.val∈G then restoreHomogeneousAxisTerm n G a b c d else 0) := by
  rw [←cycleFold_sub]
  congr 1
  funext a b c d
  by_cases hd : edge b.val d.val∈G <;> simp [restoreHomogeneousAxisTrim,hd]

/-- Domain-specific deterministic final error ledger; the leading
    coefficient is in ordered true units, before dividing by the
    unchanged q_H capacity. Each named error is a quantity already
    controlled by its own actual source or finite chart. -/
theorem restore_ordered_residual_exact (n : ℕ) (w : PrefixTrace (lowerCommonSteps n))
    (ref : RestoreAxisCellFamily n) :
    let G := host (physicalCompleteGraph n) w
    let S := cycleFold (restoreSingleGateActualAxis n G)
    let RawAxis := cycleFold (restoreOneDiagonalAC n G)
    let Packed := restorePackedAxisTotal ref w
    let HomAxis := cycleFold (restoreHomogeneousAxisTrim n G)
    let Extra := cycleFold (fun a b c d=>if edge b.val d.val∈G then restoreHomogeneousAxisTerm n G a b c d else 0)
    restoreOrderedRaw n G-2*restoreDiamondCount (n:=n) G*restoreHomogeneousDiamondAmplitude (lowerCommonD n) =
      2*(RawAxis-Packed)+2*(Packed-HomAxis)-2*Extra+4*S+restoreDoubleDiagonalRaw n G := by
  intro G S RawAxis Packed HomAxis Extra
  have hR : restoreOrderedRaw n G=2*RawAxis+restoreDoubleDiagonalRaw n G :=
    restore_ordered_raw_axis_split n G
  have hH : HomAxis=(cycleFold (restoreHomogeneousAxisTerm n G))-Extra :=
    restore_homogeneous_axis_trim_exact n G
  rw [restore_homogeneous_axis_literal_fold] at hH
  change HomAxis=(2*S+restoreDiamondCount (n:=n) G*restoreHomogeneousDiamondAmplitude (lowerCommonD n))-Extra at hH
  rw [hR,hH]
  ring

end
end JSP960.TrueFourCycle
