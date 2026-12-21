module

public import TrueFourCycleIndependentOffShortTrueClockVolumeAndStoppedFirstDebt
public import TrueFourCycleIndependentOffShortOriginalRowReadout
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- The actual normalized transition entries, with a sum over real
offers prior to counting the two distinct exit incidences. -/
def offShortTrueIncidenceMatrix (G : Graph) (T : Finset Offer)
    (hw : ∀ τ∈T,Eligible G τ) (h : ℝ) :
    Matrix (CutEdge G) (CutEdge G) ℝ :=
  fun e j=>h⁻¹*∑ τ : CutFace T,
    if e∈physicalFace G T hw τ ∧ j∈physicalFace G T hw τ ∧ j≠e then (1:ℝ) else 0

theorem off_short_true_incidence_symmetric
    (G : Graph) (T : Finset Offer) (hw : ∀ τ∈T,Eligible G τ) (h : ℝ) :
    Matrix.transpose (offShortTrueIncidenceMatrix G T hw h)=offShortTrueIncidenceMatrix G T hw h := by
  ext e j
  change h⁻¹*(∑ τ : CutFace T, if j∈physicalFace G T hw τ ∧
    e∈physicalFace G T hw τ ∧ e≠j then (1:ℝ) else 0) =
    h⁻¹*(∑ τ : CutFace T, if e∈physicalFace G T hw τ ∧
    j∈physicalFace G T hw τ ∧ j≠e then (1:ℝ) else 0)
  congr 1
  apply Finset.sum_congr rfl
  intro τ _
  by_cases he : e∈physicalFace G T hw τ <;>
    by_cases hj : j∈physicalFace G T hw τ <;>
    by_cases hne : e=j <;>
    simp [he,hj,hne,eq_comm]

theorem off_short_true_incidence_power_fixed_pivot
    (G : Graph) (T : Finset Offer) (hw : ∀ τ∈T,Eligible G τ) (h : ℝ)
    (k : ℕ) (f : CutEdge G) :
    (∑ e : CutEdge G,((offShortTrueIncidenceMatrix G T hw h)^k) e f) =
      ∑ e : CutEdge G,((offShortTrueIncidenceMatrix G T hw h)^k) f e := by
  let B := offShortTrueIncidenceMatrix G T hw h
  have hs : Matrix.transpose (B^k)=B^k := by
    rw [Matrix.transpose_pow]
    unfold B
    rw [off_short_true_incidence_symmetric]
  exact Finset.sum_congr rfl fun e _=>
    congrArg (fun M : Matrix (CutEdge G) (CutEdge G) ℝ=>M f e) hs

end
end JSP960.TrueFourCycle
