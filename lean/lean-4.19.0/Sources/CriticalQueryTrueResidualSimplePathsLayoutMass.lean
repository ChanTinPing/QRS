module

public import CriticalQueryTrueResidualSimplePathsWideMass
public import TerminalDegreePrivateForkMass
public import TerminalDegreeDefectFactorialSeries
public import TerminalDegreeFiniteMeasureSeries
public import BookSingleSurvivalFixedCodeMass
@[expose] public section

/-! In the actual private tape, a legal pair of retained ancestries
is paid by the analytic three-chain envelope. This accounts for all
competitor failures without conditioning on unobserved continuations. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset MeasureTheory Set JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival Catalog Visits PriorCompetition RareCover PathLayout LayoutDegrees
open PreparedWitness PreparedCalibration BlockAssembly ConcreteBlocks FirstKeep
open ContinuousConditioning WitnessTilt FixedCodeMass OffPathTiming OffPathEnvelope LongBin WitnessMass
open scoped List ENNReal BigOperators
noncomputable section
variable {R : Type*} [Fintype R] {g : Graph} {os : List Offer} {L : ℕ}
local instance : DecidableEq Offer := Classical.decEq _
local instance : DecidableEq (Address R g os L) := Classical.decEq _
local instance (X : Layout R os L) (f : R→Finset (HostEdge g)) :
  Fintype (Opps X f) := Fintype.ofFinite _
local instance (X : Layout R os L) (f : R→Finset (HostEdge g)) :
  DecidableEq (Opps X f) := Classical.decEq _

set_option maxHeartbeats 1600000 in
theorem p3_two_root_layout_mass
    (X : Layout R os L) (focus : R→Finset (HostEdge g)) (fuel : ℕ) (hF : fuel≤L+1) (t : ℝ)
    {D : ℝ} (hD : 0<D) (hCal : SiteCalibrated X focus D fuel)
    (hLeft : X.stem++X.left∈routes (rootCall (L:=L) X.r (focus X.r)) (X.stem++X.left).length)
    (hRight : X.stem++X.right∈routes (rootCall (L:=L) X.s (focus X.s)) (X.stem++X.right).length) :
    ((Measure.pi (fun _ : Address R g os L=>clockMeasure))
      {z | (∀ o,z o∈Icc (0:ℝ) 1) ∧
        pathConditions z fuel (rootCall X.r (focus X.r)) t (X.stem++X.left) ∧
        pathConditions z fuel (rootCall X.s (focus X.s)) t (X.stem++X.right)}).toReal ≤
      (scale D)^3*coeff (2*timeBudget D) X.stem.length *
        coeff (2*timeBudget D) X.left.length*coeff (2*timeBudget D) X.right.length := by
  classical
  let P := prepared X focus fuel hF
  let μ := Measure.pi (fun _ : Address R g os L=>clockMeasure)
  let a := X.stem.length
  let b := X.left.length
  let c := X.right.length
  have hN : {z | (∀ o,z o∈Icc (0:ℝ) 1) ∧
        pathConditions z fuel (rootCall X.r (focus X.r)) t (X.stem++X.left) ∧
        pathConditions z fuel (rootCall X.s (focus X.s)) t (X.stem++X.right)} ⊆ (Shape.needs P) := by
    intro z hz
    exact paths_imply_prepared_needs X focus fuel hF z t t hz.2.1 hz.2.2 (fun j=>hz.1 _)
  have hLegal (j : Ind X) : X.clock focus j∈catalog (X.clock focus j).1 := by
    rcases Layout.clock_on_path X focus j with ⟨i,hh⟩|⟨i,hh⟩
    · rw [hh]
      exact routes_slot_legal _ _ _ hLeft _ (LayoutCharge.addressAt_mem _ _ i)
    · rw [hh]
      exact routes_slot_legal _ _ _ hRight _ (LayoutCharge.addressAt_mem _ _ i)
  have hcal := prepared_calibrated X focus hD.le fuel hF hLegal hCal
  have hm : μ (Shape.needs P)≤timingBound D (localK D (a+b+c)) a b c := Shape.unconditional_mass_le P hD _ hcal
  have hFac (j : ℕ) : (j.factorial:ℝ≥0∞)⁻¹≠⊤ := by
    rw [ENNReal.inv_ne_top]
    exact_mod_cast Nat.factorial_ne_zero j
  have hTop : timingBound D (localK D (a+b+c)) a b c≠⊤ := by
    unfold timingBound localK
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (hFac a) (hFac b)) (hFac c))
  have hh := ENNReal.toReal_mono hTop ((measure_mono (μ:=μ) hN).trans hm)
  refine hh.trans_eq ?_
  have hs : 0≤(scale D)^3*(2:ℝ)^(a+b+c) :=
    mul_nonneg (pow_nonneg (scale_pos hD.le).le _) (by positivity)
  have hb := AnnealedBudget.timeBudget_nonneg hD
  unfold timingBound localK coeff
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hs,ENNReal.toReal_ofReal hb]
  simp only [mul_pow,pow_add]
  dsimp only [a,b,c]
  ring

#print axioms p3_two_root_layout_mass
end
end JSP960.TerminalDegreeAdaptive

