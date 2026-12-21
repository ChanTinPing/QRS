module

public import ERGridRows
@[expose] public section

/-! Preserve calibration exactly, including the rows of zero mass. -/
noncomputable section
namespace Response.ERLower.Chart
open MeasureTheory Finset Filter Response.ER QRSColour Response.ER.Probe
open scoped Classical Topology

variable {k n : ℕ} {d : ℝ} (hk : 2 ≤ k)

namespace Cover

variable {δ : ℝ} (C : Cover UnitInterval δ) (E : Cover (Hard k) δ)
  (μ : ProbabilityMeasure (T k)) {P : ER.Law}


variable (h : Balanced P μ)
include h

theorem row_cal (i : C.I) (a : Fin k) :
    (C.row i).read μ (fun t => t.2.val a) =
      ((C.row i).mass μ - (C.row i).read μ (fun t => t.1.val))/(k:ℝ) := by
  let g : C(UnitInterval,ℝ) := ⟨fun s => C.w i s * s.val,(C.w i).continuous.mul continuous_subtypeVal⟩
  change (∫ t, C.w i t.1 * t.2.val a ∂μ.toMeasure) =
    ((∫ t, C.w i t.1 ∂μ.toMeasure) - (∫ t, g t.1 ∂μ.toMeasure))/(k:ℝ)
  rw [h.2 (C.w i) a,h.1 (C.w i),h.1 g,
    ← integral_sub ((C.w i).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    ← integral_div]
  exact integral_congr_ae (Eventually.of_forall fun s => by
    change C.w i s * ((1-s.val)/k) = (C.w i s - C.w i s * s.val)/k
    rw [← mul_div_assoc,mul_sub,mul_one])

theorem cols_cal (i : C.I) (a : Fin k) :
    avg (C.cols E μ i) (fun j => ((C.cell E i j).hard μ).val a) =
      (1-((C.row i).base μ).val)/(k:ℝ) := by
  by_cases hz : (C.row i).mass μ = 0
  · simp [avg,Mask.base,hz,Mask.hard,C.zero_cell E μ i hz]
  apply mul_left_cancel₀ hz
  unfold avg
  rw [mul_sum]
  simp only [← mul_assoc,C.cols_eq E μ i,Mask.hard_eq]
  rw [C.cells E μ i (Mask.hard_cont a),C.row_cal μ h i a,← mul_div_assoc,mul_sub,mul_one,Mask.base_eq]

def grid : Grid k where
  D := C.I
  X := C.I × E.I
  fd := C.finite
  fx := inferInstance
  u := C.prior μ
  v i := SATGraph.push (C.cols E μ i) (fun j => (i,j))
  base i := (C.row i).base μ
  hard z := (C.cell E z.1 z.2).hard μ
  cal i a := (SATGraph.avg_push _ _ _).trans (C.cols_cal E μ h i a)

theorem grid_wild :
    avg (C.grid E μ h).u (fun i => ((C.grid E μ h).base i).val) = wild P := by
  change ∑ i, (C.row i).mass μ * ((C.row i).base μ).val = wild P
  simp only [Mask.base_eq]
  rw [C.rows μ (f:=fun t => t.1.val) (by fun_prop)]
  exact h.1 ⟨fun s => s.val,continuous_subtypeVal⟩

theorem grid_read (f : C(T k,ℝ)) :
    (∫ t, f t ∂(C.grid E μ h).law.toMeasure) =
      ∑ i, ∑ j, (C.cell E i j).mass μ * f ((C.row i).base μ,(C.cell E i j).hard μ) := by
  rw [Grid.read,Grid.avg_pair]
  change ∑ i, (C.row i).mass μ * avg (SATGraph.push (C.cols E μ i) (fun j => (i,j)))
    (fun z => f ((C.row i).base μ,(C.cell E z.1 z.2).hard μ)) = _
  simp only [SATGraph.avg_push]
  simp only [avg,mul_sum,← mul_assoc,C.cols_eq E μ]

end Cover
#print axioms Cover.grid_read
end Response.ERLower.Chart
