module

public import TerminalDegreeForkLayerCount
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

def DegreeLegalFork (c : Call R g os L) (x : DegreeForkWords os) : Prop :=
  (∀ p : List (OfferType os),p <+: x.1++x.2.1 → p <+: x.1++x.2.2 → p <+: x.1) ∧
  (x.1++x.2.1).length≤L+1 ∧ (x.1++x.2.2).length≤L+1 ∧
  x.1++x.2.1∈routes c (x.1++x.2.1).length ∧ x.1++x.2.2∈routes c (x.1++x.2.2).length

omit [Fintype R] in
def degreeForkLayout (r : R) (f : Finset (HostEdge g)) (x : DegreeForkWords os)
    (h : DegreeLegalFork (rootCall (L:=L) r f) x) : Layout R os L :=
  ⟨r,r,x.1,x.2.1,x.2.2,fun h=> (h rfl).elim,fun _=>h.1,h.2.1,h.2.2.1⟩

omit [Fintype R] in
theorem degree_fork_layout_legal (r : R) (focus : R→Finset (HostEdge g)) (x : DegreeForkWords os)
    (h : DegreeLegalFork (rootCall (L:=L) r (focus r)) x)
    (j : Ind (degreeForkLayout r (focus r) x h)) :
    (degreeForkLayout r (focus r) x h).clock focus j ∈
      catalog ((degreeForkLayout r (focus r) x h).clock focus j).1 := by
  let X := degreeForkLayout r (focus r) x h
  rcases Layout.clock_on_path X focus j with ⟨i,hi⟩ | ⟨i,hi⟩
  · rw [hi]
    exact routes_slot_legal _ _ _ h.2.2.2.1 _ (LayoutCharge.addressAt_mem _ _ i)
  · rw [hi]
    exact routes_slot_legal _ _ _ h.2.2.2.2 _ (LayoutCharge.addressAt_mem _ _ i)

set_option maxHeartbeats 1600000 in
theorem degree_fork_word_mass
    (r : R) (focus : R→Finset (HostEdge g)) (fuel : ℕ) (hF : fuel≤L+1) (t : ℝ)
    (x : DegreeForkWords os) (h : DegreeLegalFork (rootCall (L:=L) r (focus r)) x)
    {D : ℝ} (hD : 0<D) (hCal : SiteCalibrated (degreeForkLayout r (focus r) x h) focus D fuel) :
    ((Measure.pi (fun _ : Address R g os L=>clockMeasure))
      {z | (∀ o,z o∈Icc (0:ℝ) 1) ∧
        pathConditions z fuel (rootCall r (focus r)) t (x.1++x.2.1) ∧
        pathConditions z fuel (rootCall r (focus r)) t (x.1++x.2.2)}).toReal ≤
      (scale D)^3*coeff (2*timeBudget D) x.1.length *
        coeff (2*timeBudget D) x.2.1.length*coeff (2*timeBudget D) x.2.2.length := by
  classical
  let X := degreeForkLayout r (focus r) x h
  let P := prepared X focus fuel hF
  let μ := Measure.pi (fun _ : Address R g os L=>clockMeasure)
  let a := x.1.length
  let b := x.2.1.length
  let c := x.2.2.length
  have hN : {z | (∀ o,z o∈Icc (0:ℝ) 1) ∧
        pathConditions z fuel (rootCall r (focus r)) t (x.1++x.2.1) ∧
        pathConditions z fuel (rootCall r (focus r)) t (x.1++x.2.2)} ⊆ (Shape.needs P) := by
    intro z hz
    exact paths_imply_prepared_needs X focus fuel hF z t t hz.2.1 hz.2.2 (fun j=>hz.1 _)
  have hcal := prepared_calibrated X focus hD.le fuel hF
    (degree_fork_layout_legal r focus x h) hCal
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

theorem degree_fork_bucket_mass
    (r : R) (focus : R→Finset (HostEdge g)) (fuel : ℕ) (hF : fuel≤L+1) (t : ℝ)
    (A B C : ℕ) (W : Finset (DegreeForkWords os))
    (hLen : ∀ x∈W,x.1.length=A ∧ x.2.1.length=B ∧ x.2.2.length=C)
    (hLeg : ∀ x∈W,DegreeLegalFork (rootCall (L:=L) r (focus r)) x)
    {D : ℝ} (hD : 0<D)
    (hCal : ∀ x (hx : x∈W),SiteCalibrated (degreeForkLayout r (focus r) x (hLeg x hx)) focus D fuel) :
    ((Measure.pi (fun _ : Address R g os L=>clockMeasure))
      {z | (∀ o,z o∈Icc (0:ℝ) 1) ∧ ∃ x∈W,
        pathConditions z fuel (rootCall r (focus r)) t (x.1++x.2.1) ∧
        pathConditions z fuel (rootCall r (focus r)) t (x.1++x.2.2)}).toReal ≤
      (W.card:ℝ)*((scale D)^3*coeff (2*timeBudget D) A*coeff (2*timeBudget D) B*coeff (2*timeBudget D) C) := by
  classical
  let μ := Measure.pi (fun _ : Address R g os L=>clockMeasure)
  let E (x : DegreeForkWords os) : Set (Address R g os L→ℝ) :=
    {z | (∀ o,z o∈Icc (0:ℝ) 1) ∧ pathConditions z fuel (rootCall r (focus r)) t (x.1++x.2.1) ∧
        pathConditions z fuel (rootCall r (focus r)) t (x.1++x.2.2)}
  have hBounds (x) (hx : x∈W) := degree_fork_word_mass r focus fuel hF t x (hLeg x hx) hD (hCal x hx)
  let T : Set (Address R g os L→ℝ) :=
    {z | (∀ o,z o∈Icc (0:ℝ) 1) ∧ ∃ x∈W,
        pathConditions z fuel (rootCall r (focus r)) t (x.1++x.2.1) ∧
        pathConditions z fuel (rootCall r (focus r)) t (x.1++x.2.2)}
  have h := degree_measure_cover_real μ W T E (by
    intro z hz
    obtain ⟨hU,x,hx,h1,h2⟩:=hz
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hU,h1,h2⟩)
  apply h.trans
  have hh : ∀ x∈W,(μ (E x)).toReal≤
      (scale D)^3*coeff (2*timeBudget D) A*coeff (2*timeBudget D) B*coeff (2*timeBudget D) C := by
    intro x hx
    simpa only [(hLen x hx).1,(hLen x hx).2.1,(hLen x hx).2.2] using hBounds x hx
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hh

#print axioms degree_fork_word_mass
#print axioms degree_fork_bucket_mass
end
end JSP960.TerminalDegreeAdaptive
