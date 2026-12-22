module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact random 3-SAT threshold

The original model uses signed clauses on three distinct variables.
The law with replacement and the law with distinct signed clauses have
the same threshold, given by a zero of the stationary survey score in a
specified moment box. Above the threshold the probability of any assignment
violating only a sufficiently small linear number of clauses decays
exponentially.
-/

noncomputable section
open Finset MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Topology BigOperators

namespace Palomar.Sat3.Model

namespace Response.ER

abbrev UnitInterval := Set.Icc (0:ℝ) 1
abbrev Law := ProbabilityMeasure UnitInterval

def poissonMass (d : ℝ) (j : ℕ) := exp (-d) * d^j / j.factorial

theorem mass_nonneg {d : ℝ} (hd : 0 ≤ d) (j : ℕ) : 0 ≤ poissonMass d j := by
  unfold poissonMass
  positivity

theorem mass_total {d : ℝ} (hd : 0 ≤ d) : HasSum (poissonMass d) 1 :=
  hasSum_one_poissonMeasure ⟨d,hd⟩

end Response.ER

namespace Response.SAT
open ER (UnitInterval Law poissonMass mass_nonneg mass_total)

abbrev Input := UnitInterval × UnitInterval
def stay (p : Input) := 1 - p.1.val*p.2.val

theorem stay_mem (p : Input) : stay p ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr ((mul_le_of_le_one_left p.2.property.1 p.1.property.2).trans p.2.property.2),
    sub_le_self _ (mul_nonneg p.1.property.1 p.2.property.1)⟩

def independent (P Q : Law) := P.toMeasure.prod Q.toMeasure

instance independent_prob (P Q : Law) : IsProbabilityMeasure (independent P Q) := by
  unfold independent
  infer_instance

def mult (x y : UnitInterval) : UnitInterval :=
  ⟨x.val*y.val,mul_nonneg x.property.1 y.property.1,
    (mul_le_of_le_one_right x.property.1 y.property.2).trans x.property.2⟩

def avoid (x y : UnitInterval) : UnitInterval := ⟨stay (x,y),stay_mem _⟩

theorem mult_cont : Continuous (Function.uncurry mult) := by
  unfold Function.uncurry mult
  fun_prop

theorem avoid_cont : Continuous (Function.uncurry avoid) := by
  unfold Function.uncurry avoid stay
  fun_prop

variable {f : UnitInterval → UnitInterval → UnitInterval}

def pushScalar (hf : Continuous (Function.uncurry f)) (ρ σ : Law) : Law :=
  ⟨(independent ρ σ).map (Function.uncurry f),by
    constructor
    rw [Measure.map_apply hf.measurable MeasurableSet.univ]
    simp⟩

def poissonMix {X : Type} [MeasurableSpace X] (d : ℝ)
    (p : ℕ → ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨Measure.sum (fun j => ENNReal.ofReal (poissonMass (max d 0) j) • (p j).toMeasure),by
    constructor
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [_root_.smul_apply,measure_univ,smul_eq_mul,mul_one]
    have hd : 0 ≤ max d 0 := le_max_right _ _
    rw [← ENNReal.ofReal_tsum_of_nonneg (mass_nonneg hd) (mass_total hd).summable,
      (mass_total hd).tsum_eq,ENNReal.ofReal_one]⟩

def fullValue : UnitInterval := ⟨1,by simp⟩

def priorBranch (ρ : Law) : ℕ → Law
  | 0 => ⟨Measure.dirac fullValue, inferInstance⟩
  | j+1 => pushScalar mult_cont (priorBranch ρ j) (pushScalar avoid_cont ρ ρ)

def armPrior (d : ℝ) (ρ : Law) : Law := poissonMix d (priorBranch ρ)

def W (a b : ℝ) := a + b - a*b
def force (a b : ℝ) := (1-a)*b
def update (a b : ℝ) := force a b / W a b
def clause (x y z : ℝ) := 1 - x*y*z

theorem balance (a b : ℝ) : W a b = a + force a b := by unfold W force; ring

def alive (x y : UnitInterval) : UnitInterval :=
  ⟨W x.val y.val,by
    rw [balance]
    exact add_nonneg x.property.1 (mul_nonneg (sub_nonneg.mpr x.property.2) y.property.1),
    by unfold W; nlinarith [mul_nonneg (sub_nonneg.mpr x.property.2) (sub_nonneg.mpr y.property.2)]⟩

def fires (x y : UnitInterval) : UnitInterval :=
  ⟨force x.val y.val, mul_nonneg (sub_nonneg.mpr x.property.2) y.property.1,
    (mul_le_of_le_one_right (sub_nonneg.mpr x.property.2) y.property.2).trans
      (sub_le_self _ x.property.1)⟩

def report (x y : UnitInterval) : UnitInterval :=
  ⟨update x.val y.val, div_nonneg (fires x y).property.1 (alive x y).property.1, by
    rcases (alive x y).property.1.eq_or_lt with hh|hh
    · change 0 = W x.val y.val at hh
      simp [update,← hh]
    apply (div_le_one hh).mpr
    change force _ _ ≤ W _ _
    rw [balance]
    exact le_add_of_nonneg_left x.property.1⟩

theorem report_meas : Measurable (Function.uncurry report) := by
  unfold Function.uncurry report update force W
  fun_prop

/-- Draw two independent Poisson arms and return the normalized outgoing warning. -/
def scalar (d : ℝ) (ρ : Law) : Law :=
  ⟨(independent (armPrior d ρ) (armPrior d ρ)).map (Function.uncurry report), by
    constructor
    rw [Measure.map_apply report_meas MeasurableSet.univ]
    simp⟩

def Regular (ρ : Law) :=
  (∀ᵐ x ∂ρ.toMeasure, x.val < 1) ∧ Integrable (fun x => (1-x.val)⁻¹) ρ.toMeasure

end Response.SAT

namespace Response.SATModel
open ER (Law)

section
open scoped Classical
abbrev Lit (n : ℕ) := Fin n × Bool
abbrev Clause (n : ℕ) := Fin 3 → Lit n
abbrev Formula (n m : ℕ) := Fin m → Clause n
abbrev Assignment (n : ℕ) := Fin n → Bool

variable {n m : ℕ}

def violations (F : Formula n m) (σ : Assignment n) : ℕ :=
  (Finset.univ.filter fun i => ∀ j : Fin 3, σ (F i j).1 ≠ (F i j).2).card

def opt (F : Formula n m) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (violations F)

def fixedSat (n m : ℕ) : ℝ :=
  𝔼 F : Formula n m, if opt F = 0 then (1 : ℝ) else 0

def test (P : Prop) : ℝ := if P then 1 else 0

variable {n m k : ℕ}

def proper (c : Fin k → Lit n) := Function.Injective (fun i => (c i).1)

def clauseKey (c : Clause n) : Finset (Lit n) := univ.image c

def admissible (unique : Bool) (F : Formula n m) : Prop :=
  (∀ i, proper (F i)) ∧ (unique = true → Function.Injective (fun i => clauseKey (F i)))

def conditionMass (unique : Bool) (n m : ℕ) : ℝ :=
  𝔼 F : Formula n m, test (admissible unique F)

def properSat (unique : Bool) (n m : ℕ) : ℝ :=
  (𝔼 F : Formula n m, test (admissible unique F ∧ opt F = 0)) / conditionMass unique n m

def admissibleCount (u : Bool) (n m : ℕ) : ℕ :=
  (Finset.univ.filter fun F : Formula n m => admissible u F).card

def solvedCount (u : Bool) (n m : ℕ) : ℕ :=
  (Finset.univ.filter fun F : Formula n m => admissible u F ∧
    ∃ σ : Fin n → Bool, ∀ i : Fin m, ∃ j : Fin 3, σ (F i j).1 = (F i j).2).card

end

def moment (P : Law) (j : ℕ) : ℝ := ∫ x, x.val ^ j ∂P.toMeasure

def invMoment (P : Law) : ℝ := ∫ x, (1 - x.val)⁻¹ ∂P.toMeasure

namespace Upper
open SAT (armPrior)

open scoped Classical in
def scarce (n m : ℕ) (c : ℝ) : ℝ :=
  𝔼 F : Formula n m, test ((opt F:ℝ) ≤ c*n)

open scoped Classical in
def properScarce (u : Bool) (n m : ℕ) (c : ℝ) : ℝ :=
  (𝔼 F : Formula n m, test (admissible u F ∧ (opt F:ℝ) ≤ c*n)) / conditionMass u n m

def miss (d : ℝ) (P : Law) (s : ℕ) :=
  ∫ x, (1-x.val)^s ∂(armPrior d P).toMeasure

def edgePrice (P : Law) : ℝ := ∑' j : ℕ, moment P (j+1)^3 / (j+1)

/-- The trial score is the series form of the logarithmic vertex and clause terms. -/
def vertexPrice (d : ℝ) (P : Law) :=
  ∑' j : ℕ, miss d P (j+1)^2 / (j+1)

def trial (α : ℝ) (P : Law) := vertexPrice (3*α/2) P - 2*α*edgePrice P

end Upper

open Upper

structure ZeroAt (b : ℝ) (P : Law) : Prop where
  nonneg : 0 ≤ b
  regular : SAT.Regular P
  nonzero : 0 < moment P 1
  stationary : SAT.scalar (3*b/2) P = P
  score : trial b P = 0

end Response.SATModel

namespace Response.SATSign
open ER (Law)
open SATModel (moment)

structure Box where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

/-- Ceiling division, for a positive denominator, including negative numerators. -/
def ceilDiv (a b : Int) : Int := -((-a) / b)

def Box.Holds (I : Box) (d : ℤ) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ (d : ℝ) * x ∧ (d : ℝ) * x ≤ (I.hi : ℝ)

def orbitScale : Int := 2^108

def orbitRows : List (Nat × Int × Int) :=
  [(1, 4291990799, 4291995953),
   (2, 2672612650, 2672628638),
   (3, 1918211014, 1918231269),
   (4, 1483542034, 1483563738),
   (5, 1201681240, 1201703210),
   (6, 1004597915, 1004619648),
   (7, 859379518, 859400799),
   (8, 748164749, 748185482),
   (9, 660425575, 660445728),
   (10, 589556762, 589576345),
   (11, 531206653, 531225681),
   (12, 482393103, 482411621),
   (13, 441005153, 441023172),
   (14, 405507392, 405524968),
   (15, 374756944, 374774104),
   (16, 347885910, 347902665),
   (17, 324223725, 324240101),
   (18, 303244371, 303260390),
   (19, 284529544, 284545249),
   (20, 267742594, 267757998),
   (21, 252609629, 252624746),
   (22, 238905634, 238920480),
   (23, 226444099, 226458686),
   (24, 215069162, 215083507),
   (25, 204649616, 204663731),
   (26, 195074250, 195088147),
   (27, 186248196, 186261909),
   (28, 178090090, 178103623),
   (29, 170529736, 170543097),
   (30, 163506280, 163519479),
   (31, 156966722, 156979769),
   (32, 150864698, 150877598),
   (33, 145159482, 145172237),
   (34, 139815152, 139827778),
   (35, 134799930, 134812431),
   (36, 130085589, 130097968),
   (40, 113772146, 113784100),
   (45, 97791697, 97803188),
   (50, 85291719, 85302880),
   (56, 73520481, 73531302),
   (63, 62909835, 62920342),
   (70, 54653010, 54663295),
   (78, 47241415, 47251471),
   (87, 40730540, 40740440),
   (97, 35093645, 35103437),
   (108, 30259228, 30268957),
   (120, 26136502, 26146253),
   (134, 22394065, 22403882),
   (149, 19281100, 19291032),
   (166, 16538055, 16548190),
   (185, 14163760, 14174097),
   (206, 12132591, 12143214),
   (229, 10407539, 10418544),
   (255, 8897102, 8908531),
   (284, 7596529, 7608489),
   (316, 6488867, 6501380),
   (351, 5551709, 5564888),
   (390, 4743313, 4757268),
   (433, 4053588, 4068418),
   (481, 3458161, 3473982),
   (534, 2950144, 2967069),
   (593, 2513369, 2531497),
   (659, 2136767, 2156236),
   (732, 1816038, 1836979),
   (813, 1542021, 1564560),
   (903, 1307705, 1332050),
   (1003, 1107480, 1133863),
   (1114, 936662, 965272),
   (1237, 791162, 822218),
   (1374, 666603, 700379),
   (1526, 560426, 597182),
   (1593, 521564, 559642)]

def orbitLimits : List (Nat × Box) := orbitRows.map fun (i, l, u) =>
  (i, ⟨ceilDiv (l * orbitScale) 10000000000, u * orbitScale / 10000000000⟩)

def InOrbitLimits (ρ : Law) : Prop :=
  ∀ s ∈ orbitLimits, s.2.Holds orbitScale (moment ρ s.1)

end Response.SATSign

namespace Response.SATModel.Field
open ER (Law)

def lower : ℝ := 4.2667842939638
def upper : ℝ := 4.2667842940245

def Box : Set Law :=
  {P | SATSign.InOrbitLimits P ∧ SAT.Regular P ∧ invMoment P ≤ 5}

end Response.SATModel.Field

end Palomar.Sat3.Model

namespace Palomar.Sat3
open Model.Response.SATModel Model.Response.SATModel.Upper Model.Response.SATModel.Field

/-- The densities in the certified bracket that have a regular nonzero
stationary warning law in the specified moment box and zero trial score. -/
def roots : Set ℝ := {b | b ∈ Set.Ioo lower upper ∧ ∃ P ∈ Box, ZeroAt b P}

/-- The threshold is the unique density in the certified zero set. -/
def density : ℝ := sInf roots

/-- The score zero exists, belongs to the open numerical bracket and
has a unique witnessing law within the stated class. -/
theorem root_spec :
    4.2667842939638 < density ∧ density < 4.2667842940245 ∧
    ∃ P ∈ Box, ZeroAt density P ∧
      ∀ {b : ℝ} {Q : Model.Response.ER.Law}, b ∈ Set.Ioo lower upper →
        Q ∈ Box → ZeroAt b Q → b = density ∧ Q = P := by
  sorry

/-- For any clause count with limiting density a, the original
proper-clause models have an eventually nonempty finite sample space.
Below the root, satisfiability tends to one in both original models and
in the auxiliary independent literal model. Above the root the chance
that even the best assignment violates at most a positive linear number
of clauses decays exponentially in each model. -/
theorem random_3sat_threshold {a : ℝ} {m : ℕ → ℕ} (ha : 0 ≤ a)
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 a)) :
    (∀ u, ∀ᶠ n in atTop, 0 < admissibleCount u n (m n)) ∧
    (a < density →
      Tendsto (fun n => fixedSat n (m n)) atTop (𝓝 1) ∧
      ∀ u, Tendsto (fun n => (solvedCount u n (m n) : ℝ) /
        admissibleCount u n (m n)) atTop (𝓝 1)) ∧
    (density < a →
      (Tendsto (fun n => fixedSat n (m n)) atTop (𝓝 0) ∧
      ∀ u, Tendsto (fun n => (solvedCount u n (m n) : ℝ) /
        admissibleCount u n (m n)) atTop (𝓝 0)) ∧
      ∃ r k : ℝ, 0 < r ∧ 0 < k ∧ ∀ᶠ n in atTop,
        scarce n (m n) r ≤ exp (-k*n) ∧
        ∀ u, properScarce u n (m n) r ≤ exp (-k*n + 8*(a+1))) := by
  sorry

end Palomar.Sat3
