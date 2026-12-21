module

public import ERGridMask
public import Response.SATGraph.Processing
@[expose] public section

/-! Split the law by a partition in the scalar coordinate, then
independently by a partition in the hard coordinates. -/
noncomputable section
namespace Response.ERLower.Chart
open MeasureTheory Finset Filter Response.ER QRSColour Response.ER.Probe
open scoped Classical Topology

variable {k n : ℕ} {d : ℝ} (hk : 2 ≤ k)

namespace Cover

variable {δ : ℝ} (C : Cover UnitInterval δ) (E : Cover (Hard k) δ)
  (μ : ProbabilityMeasure (T k)) {P : ER.Law}


def row (i : C.I) : Mask k :=
  ⟨⟨fun t => C.w i t.1,(C.w i).continuous.comp continuous_fst⟩, fun _ => C.nn _ _⟩

def cell (i : C.I) (j : E.I) : Mask k :=
  ⟨⟨fun t => C.w i t.1 * E.w j t.2,((C.w i).continuous.comp continuous_fst).mul ((E.w j).continuous.comp continuous_snd)⟩, fun _ => mul_nonneg (C.nn _ _) (E.nn _ _)⟩

theorem cells (i : C.I) {f : T k → ℝ} (hf : Continuous f) :
    ∑ j, (C.cell E i j).read μ f = (C.row i).read μ f := by
  unfold Mask.read
  rw [← integral_finsetSum _ (fun j _ => Mask.int μ (f:=fun t => (C.cell E i j).w t * f t) (((C.cell E i j).w.continuous).mul hf))]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    change ∑ j, C.w i t.1 * E.w j t.2 * f t = C.w i t.1 * f t
    rw [← sum_mul,← mul_sum,E.total,mul_one]

theorem rows {f : T k → ℝ} (hf : Continuous f) :
    ∑ i, (C.row i).read μ f = ∫ t, f t ∂μ.toMeasure := by
  unfold Mask.read
  rw [← integral_finsetSum _ (fun i _ => Mask.int μ (f:=fun t => (C.row i).w t * f t) (((C.row i (k:=k)).w.continuous).mul hf))]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    change ∑ i, C.w i t.1 * f t = f t
    rw [← sum_mul,C.total,one_mul]

theorem row_mass (i : C.I) : ∑ j, (C.cell E i j).mass μ = (C.row i).mass μ := by
  simpa only [Mask.mass,Mask.read,mul_one] using C.cells E μ i (f:=fun _ => 1) continuous_const

theorem total_mass : ∑ i, (C.row i).mass μ = 1 := by
  simpa [Mask.mass,Mask.read] using C.rows μ (f:=fun _ => 1) continuous_const

def prior : Probe.Law C.I where
  w i := (C.row i).mass μ
  nonneg i := (C.row i).nn_mass μ
  total := C.total_mass μ

theorem zero_cell (i : C.I) (h : (C.row i).mass μ = 0) (j : E.I) :
    (C.cell E i j).mass μ = 0 :=
  (sum_eq_zero_iff_of_nonneg (fun j _ => (C.cell E i j).nn_mass μ)).mp
    ((C.row_mass E μ i).trans h) j (mem_univ j)

def cols (i : C.I) : Probe.Law E.I :=
  if h : (C.row i).mass μ = 0 then
    let z : Hard k := ⟨fun _ => 0,fun _ => le_rfl,by simp⟩
    ⟨fun j => E.w j z,fun j => E.nn j z,E.total z⟩
  else
    ⟨fun j => (C.cell E i j).mass μ / (C.row i).mass μ,
      fun j => div_nonneg ((C.cell E i j).nn_mass μ) ((C.row i).nn_mass μ),
      by rw [← sum_div,C.row_mass E μ,div_self h]⟩

theorem cols_eq (i : C.I) (j : E.I) :
    (C.row i).mass μ * (C.cols E μ i).w j = (C.cell E i j).mass μ := by
  unfold cols
  split
  · rename_i h
    rw [C.zero_cell E μ i h j,h,zero_mul]
  rename_i h
  exact mul_div_cancel₀ _ h

end Cover
#print axioms Cover.cols_eq
end Response.ERLower.Chart
