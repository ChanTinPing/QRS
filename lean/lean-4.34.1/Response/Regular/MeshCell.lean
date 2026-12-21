module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi
@[expose] public section

open Finset Filter Topology Real MeasureTheory
open scoped Classical
noncomputable section
namespace Response.Regular.Mesh

variable {J : Type} [Fintype J] {w : ℝ} (a : J → ℝ)

def point (w : ℝ) (a : J → ℝ) (j : J → ℤ) := fun i => (j i:ℝ)*w - a i

def cell (w : ℝ) (a : J → ℝ) (j : J → ℤ) :=
  Set.univ.pi fun i => Set.Ico (point w a j i) (point w a j i + w)

def index (w : ℝ) (a : J → ℝ) (x : J → ℝ) := fun i => ⌊(x i+a i)/w⌋

omit [Fintype J] in
theorem member (hw : 0 < w) (x : J → ℝ) (j : J → ℤ) :
    x ∈ cell w a j ↔ index w a x = j := by
  simp only [cell,Set.mem_pi,Set.mem_univ,forall_const,Set.mem_Ico,index,funext_iff,
    Int.floor_eq_iff,le_div_iff₀ hw,div_lt_iff₀ hw,point]
  exact forall_congr' fun i => by constructor <;> rintro ⟨l,u⟩ <;> constructor <;> linarith

theorem measurable (j : J → ℤ) : MeasurableSet (cell w a j) :=
  (measurableSet_pi (Set.countable_univ)).mpr (.inl (fun _ _ => measurableSet_Ico))

theorem volume_cell (j : J → ℤ) :
    volume (cell w a j) = ENNReal.ofReal w ^ Fintype.card J := by
  rw [cell,volume_pi_pi]
  simp [Real.volume_Ico]

theorem integrable (j : J → ℤ) (c : ℝ) :
    Integrable ((cell w a j).indicator fun _ => c) :=
  (integrable_indicator_iff (measurable a j)).mpr (integrableOn_const
    (by rw [volume_cell]; finiteness))

def step (w : ℝ) (a : J → ℝ) (s : Finset (J → ℤ)) (f : (J → ℤ) → ℝ) (x : J → ℝ) :=
  ∑ j ∈ s, (cell w a j).indicator (fun _ => f j) x

theorem integrate (hw : 0 < w) (s : Finset (J → ℤ)) (f : (J → ℤ) → ℝ) :
    (∫ x, step w a s f x) = w ^ Fintype.card J * ∑ j ∈ s, f j := by
  unfold step
  rw [integral_finsetSum s (fun j _ => integrable a j _),mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_indicator_const _ (measurable a j),Measure.real_def,volume_cell,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal hw.le,smul_eq_mul]

theorem evaluate (hw : 0 < w) (s : Finset (J → ℤ)) (f : (J → ℤ) → ℝ) (x : J → ℝ) :
    step w a s f x = if index w a x ∈ s then f (index w a x) else 0 := by
  simp [step,Set.indicator,member a hw]

end Response.Regular.Mesh
