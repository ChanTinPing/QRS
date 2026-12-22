module

public import TerminalDegreePrivateForkMass
@[expose] public section

/-! Unconditional one-route measure bound. A measurable prepared
event covers each literal path, so the visit cap can use linearity
rather than requiring measurability of the entire scanner transcript. -/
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

def degreePreparedPathEvent (r : R) (focus : R→Finset (HostEdge g))
    (fuel : ℕ) (hf : fuel≤L+1) (p : List (OfferType os)) (hp : p.length≤L+1) :
    Set (Address R g os L→ℝ) :=
  Shape.needs (prepared (singleLayout r p hp) focus fuel hf)

theorem degree_prepared_path_event_measurable
    (r : R) (focus : R→Finset (HostEdge g)) (fuel : ℕ) (hf : fuel≤L+1)
    (p : List (OfferType os)) (hp : p.length≤L+1) :
    MeasurableSet (degreePreparedPathEvent r focus fuel hf p hp) :=
  Shape.needs_measurable (prepared (singleLayout r p hp) focus fuel hf)

omit [Fintype R] in
theorem degree_path_in_prepared_event
    (r : R) (focus : R→Finset (HostEdge g)) (fuel : ℕ) (hf : fuel≤L+1)
    (p : List (OfferType os)) (hp : p.length≤L+1) (t : ℝ)
    (get : Address R g os L→ℝ) (hU : ∀ a,get a∈Icc (0:ℝ) 1)
    (hP : pathConditions get fuel (rootCall r (focus r)) t p) :
    get∈degreePreparedPathEvent r focus fuel hf p hp := by
  apply paths_imply_prepared_needs (singleLayout r p hp) focus fuel hf get t t hP
  · change pathConditions get fuel (rootCall r (focus r)) t []
    cases fuel <;> trivial
  · intro j
    exact hU _

theorem degree_prepared_path_mass
    (r : R) (focus : R→Finset (HostEdge g)) (fuel : ℕ) (hf : fuel≤L+1)
    (p : List (OfferType os)) (hp : p.length≤L+1)
    (hLeg : p∈routes (rootCall (L:=L) r (focus r)) p.length)
    {D : ℝ} (hD : 0<D) (hCal : SiteCalibrated (singleLayout r p hp) focus D fuel) :
    ((Measure.pi (fun _ : Address R g os L=>clockMeasure))
      (degreePreparedPathEvent r focus fuel hf p hp)).toReal≤(scale D)^3*coeff (2*timeBudget D) p.length := by
  classical
  let X := singleLayout r p hp
  let P := prepared X focus fuel hf
  let d := p.length
  have hC := prepared_calibrated X focus hD.le fuel hf
    (single_layout_legal r focus d p hp hLeg) hCal
  have hBound := @Shape.unconditional_mass_le R _ g os L (Opps X focus) _ _
    X.lenStem X.lenLeft X.lenRight P D hD _ hC
  have h : (Measure.pi (fun _ : Address R g os L => clockMeasure)) (Shape.needs P) ≤
      timingBound D (localK D d) 0 d 0 := by
    simpa only [X,singleLayout,Layout.lenStem,Layout.lenLeft,Layout.lenRight,List.length_nil,
      Nat.zero_add,Nat.add_zero,localK,d] using hBound
  have hFac : (d.factorial:ℝ≥0∞)⁻¹≠⊤ := by
    rw [ENNReal.inv_ne_top]
    exact_mod_cast Nat.factorial_ne_zero d
  have hTop : timingBound D (localK D d) 0 d 0≠⊤ := by
    unfold timingBound localK
    simp only [zero_add,add_zero,Nat.factorial_zero,Nat.cast_one,inv_one,one_mul,mul_one]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) hFac
  refine (ENNReal.toReal_mono hTop h).trans_eq ?_
  have hs : 0≤(scale D)^3*(2:ℝ)^d := mul_nonneg (pow_nonneg (scale_pos hD.le).le _) (by positivity)
  have ht := AnnealedBudget.timeBudget_nonneg hD
  unfold timingBound localK coeff
  simp only [zero_add,add_zero,Nat.factorial_zero,Nat.cast_one,inv_one,one_mul,mul_one,
    ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hs,ENNReal.toReal_ofReal ht,mul_pow,d]
  ring

#print axioms degree_prepared_path_mass
end
end JSP960.TerminalDegreeAdaptive
