module

public import SATEnergyFixedWindowSockets
public import SATEnergyRoundedProjectedAtomDraft
@[expose] public section

/-! The actual projected clause population, not its size-biased socket
version, is the root law. The extra marker is fixed at slot zero and
ignored on expansion. Positivity is checked on the very same atom. -/
noncomputable section
open scoped Classical ENNReal Topology
open MeasureTheory Filter Response.ER Finset Response.SATGraph
namespace Response.SATModel.EnergyBridge.WindowTrace
open CensusReturn

def rootMark {X : Type} (w : ExactClauseWord X) : AtWordPort X :=
  ⟨exactClauseWord w,⟨0,by change 0 < w.val.val.1; rw [w.property]; decide⟩⟩

variable {Y : Type} [Fintype Y] [Nonempty Y]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]
variable (d : ℕ) {φ : LiteralEdgeReport d → Y}

def trueRootWeights (hφ : Measurable φ) : Probe.Law (ExactClauseWord (Bool × Y)) where
  w t := actualClWordRates d φ t / Boundary.density
  nonneg _ := div_nonneg ENNReal.toReal_nonneg Boundary.density_pos.le
  total := by
    let : IsFiniteMeasure (cutActualClauseLaw d φ) := cutActualClauseLaw_finite d φ
    have hC := cutActualClause_exact_degree d hφ
    have hC' : ∀ᵐ w ∂cutActualClauseLaw d φ, w.1 ≤ 3 := hC.mono (fun _ h => h.le)
    rw [← Finset.sum_div]
    unfold actualClWordRates
    have h := exactClauseRates_sum (cutActualClauseLaw d φ) hC (fun _ => 1)
    simp only [mul_one] at h
    rw [h,boundedWordRates_total _ _ hC',cutActualClauseLaw_mass d hφ,
      div_self Boundary.density_pos.ne']

abbrev trueRoot (hφ : Measurable φ) := draw (trueRootWeights d hφ) rootMark

omit [Nonempty Y] in
theorem trueRoot_live (hφ : Measurable φ) (p : AtWordPort (Bool × Y))
    (hp : 0 < (trueRoot d hφ).real {p}) : cutActualClauseLaw d φ {p.1} ≠ 0 := by
  obtain ⟨w,rfl,hw⟩ := draw_witness _ _ p hp
  change 0 < boundedWordFrequency (cutActualClauseLaw d φ) 3 w.val / Boundary.density at hw
  rw [boundedWordFrequency_at_real_atom] at hw
  change cutActualClauseLaw d φ {w.val.val} ≠ 0
  intro h0
  simp [h0] at hw

def roundedRootIndex (φ : LiteralEdgeReport d → Y) (N : ℕ)
    (w : ClauseRows (typedCeil N (actualClWordRates d φ))) : AtWordPort (Bool × Y) :=
  rootMark w.1

abbrev roundedRoot (φ : LiteralEdgeReport d → Y) (pad : Bool × Y) (N : ℕ) :=
  uniformDraw pad (roundedRootIndex d φ N)

theorem roundedRoot_atom (hφ : Measurable φ) (pad : Bool × Y) (p : AtWordPort (Bool × Y))
    (hp : 0 < (trueRoot d hφ).real {p}) :
    Tendsto (fun n => (roundedRoot d φ pad n).real {p}) atTop (𝓝 ((trueRoot d hφ).real {p})) := by
  refine uniformDraw_tendsto pad (roundedRootIndex d φ) p hp ?_
  let f : ExactClauseWord (Bool × Y) → ℝ := fun t => if rootMark t = p then 1 else 0
  have he : (trueRoot d hφ).real {p} = (∑ w, actualClWordRates d φ w * f w) / Boundary.density := by
    rw [trueRoot, draw_point,Probe.avg,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro w _
    exact div_mul_eq_mul_div _ _ _
  rw [he]
  refine (actualRoundedClauseRootRead_tendsto d hφ f).congr fun N => ?_
  by_cases hn : Nonempty (ClauseRows (typedCeil N (actualClWordRates d φ)))
  · rw [uniformPoint,dite_eq_left hn]
    exact (roundedClauseRootRead_uniform d N φ f).symm
  · have h0 : integerMacroCount (typedCeil N (actualClWordRates d φ)) = 0 := by
      exact Nat.eq_zero_of_not_pos (fun h => hn (Fintype.card_pos_iff.mp h))
    simp only [uniformPoint,dite_eq_right hn,roundedClauseRootRead,h0,Nat.cast_zero,div_zero]

#print axioms trueRoot_live
#print axioms roundedRoot_atom
end Response.SATModel.EnergyBridge.WindowTrace
