module

public import Response.Cube.Polynomial
public import Response.Cube.Cavity
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
@[expose] public section

noncomputable section
open Set
namespace Response.Cube

def densityInv (d : ℕ) (x : ℝ) := ((min 1 (max (1/2) (1-x^3)))^(d-2))⁻¹

def clockMap (d : ℕ) (a : ℝ) := ∫ x in (0:ℝ)..a, densityInv d x

theorem inv_pos (x : ℝ) : 0 < min 1 (max (1/2) (1-x^3)) := by
  exact lt_min zero_lt_one (lt_max_of_lt_left (by norm_num))

theorem inv_cont (d : ℕ) : Continuous (densityInv d) := by
  have h : Continuous (fun x : ℝ => min 1 (max (1/2) (1-x^3))) := by fun_prop
  exact (h.pow _).inv₀ (fun x => (pow_pos (inv_pos x) _).ne')

theorem inv_one (d : ℕ) (x : ℝ) : 1 ≤ densityInv d x := by
  exact (one_le_inv₀ (pow_pos (inv_pos x) _)).mpr
    (pow_le_one₀ (inv_pos x).le (min_le_left _ _))

theorem clockMap_deriv (d : ℕ) (x : ℝ) :
    HasDerivAt (clockMap d) (densityInv d x) x :=
  intervalIntegral.integral_hasDerivAt_right ((inv_cont d).intervalIntegrable _ _)
    ((inv_cont d).stronglyMeasurableAtFilter _ _) (inv_cont d).continuousAt

theorem clockMap_mono (d : ℕ) : StrictMono (clockMap d) :=
  strictMono_of_hasDerivAt_pos (clockMap_deriv d)
    (fun x => zero_lt_one.trans_le (inv_one d x))

theorem clockMap_zero (d : ℕ) : clockMap d 0 = 0 := by simp [clockMap]

theorem clockMap_slope (d : ℕ) : Monotone (fun x => clockMap d x - x) :=
  monotone_of_hasDerivAt_nonneg (f':=fun x => densityInv d x - 1)
    (fun x => (clockMap_deriv d x).sub (hasDerivAt_id' x)) (fun x => sub_nonneg.mpr (inv_one d x))

theorem clockMap_onto (d : ℕ) : Function.Surjective (clockMap d) := by
  have hc : Continuous (clockMap d) := continuous_iff_continuousAt.mpr fun x =>
    (clockMap_deriv d x).continuousAt
  intro y
  rcases le_total 0 y with h|h
  · have a := clockMap_slope d h
    simp only [clockMap_zero,sub_zero] at a
    obtain ⟨x,_,e⟩ := intermediate_value_Icc h hc.continuousOn
      (show y ∈ Icc (clockMap d 0) (clockMap d y) from
        ⟨by rw [clockMap_zero]; exact h,sub_nonneg.mp a⟩)
    exact ⟨x,e⟩
  · have a := clockMap_slope d h
    simp only [clockMap_zero,sub_zero] at a
    obtain ⟨x,_,e⟩ := intermediate_value_Icc h hc.continuousOn
      (show y ∈ Icc (clockMap d y) (clockMap d 0) from
        ⟨sub_nonpos.mp a,by rw [clockMap_zero]; exact h⟩)
    exact ⟨x,e⟩

def clockIso (d : ℕ) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective _ (clockMap_mono d) (clockMap_onto d)

def cavityA (d : ℕ) (x : ℝ) := (clockIso d).symm x
def cavityR (d : ℕ) (x : ℝ) := ∫ s in (0:ℝ)..x, (1-cavityA d s^3)^(d-1)

theorem clock_inverse (d : ℕ) (x : ℝ) : clockMap d (cavityA d x) = x :=
  (clockIso d).apply_symm_apply _

theorem cavity_zero (d : ℕ) : cavityA d 0 = 0 :=
  (clockMap_mono d).injective ((clock_inverse d 0).trans (clockMap_zero d).symm)

theorem cavity_range (d : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ cavityA d s ∧ cavityA d s ≤ s := by
  have l := (clockIso d).symm.monotone hs
  change cavityA d 0 ≤ cavityA d s at l
  rw [cavity_zero] at l
  have a := clockMap_slope d l
  simp only [clockMap_zero,sub_zero,clock_inverse] at a
  exact ⟨l,sub_nonneg.mp a⟩

theorem cavity_law (d : ℕ) {τ : ℝ} (small : τ^3 ≤ 1/2) :
    Cavity d τ (cavityA d) (cavityR d) := by
  have cont : Continuous (cavityA d) := (clockIso d).symm.continuous
  refine ⟨cavity_zero d,by simp [cavityR],fun s hs => cavity_range d hs.1,?_,?_⟩
  · intro s hs
    have p := zero_lt_one.trans_le (inv_one d (cavityA d s))
    have der := HasDerivAt.of_local_left_inverse (cont.continuousAt (x:=s))
      (clockMap_deriv d _) p.ne' (Filter.Eventually.of_forall (clock_inverse d))
    obtain ⟨a,b⟩ := cavity_range d hs.1
    have l := (pow_le_pow_left₀ a (b.trans hs.2) 3).trans small
    have m : min 1 (max (1/2) (1-cavityA d s^3)) = 1-cavityA d s^3 := by
      rw [max_eq_right (by linarith),min_eq_right (by linarith [pow_nonneg a 3])]
    simpa only [densityInv,m,inv_inv] using der
  · intro s _
    have c : Continuous (fun z => (1-cavityA d z^3)^(d-1)) := by fun_prop
    exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
      (c.stronglyMeasurableAtFilter _ _) c.continuousAt

def exponent (C : ℕ) : ℝ := 1 / (1000*((C:ℝ)+1))

theorem exponent_small (C : ℕ) : exponent C ≤ 1/1000 :=
  one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) C])

theorem exponent_slow (C : ℕ) : (C:ℝ)*exponent C ≤ 1/1000 := by
  unfold exponent
  field_simp
  linarith

theorem eventual_law (C : ℕ) :
    ∀ᶠ d in Filter.atTop, Cavity d (windowTime (exponent C) d) (cavityA d) (cavityR d) := by
  filter_upwards [base_tends.eventually (Filter.eventually_ge_atTop 32)] with d h
  have p : 1 ≤ base d := by linarith
  have u := (time_small (exponent_small C) d).1
  have l : base d ≤ base d ^ 999 := by
    simpa using pow_le_pow_right₀ p (show (1:ℕ) ≤ 999 by decide)
  have t := u.trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) (by linarith))
  exact cavity_law d ((pow_le_of_le_one (time_pos _ _).le
    (time_small (exponent_small C) d).2 (by decide : 3 ≠ 0)).trans t)

/-- The two remaining algorithmic obligations use an explicit inverse
integral, with no ODE solution or free asymptotic parameters assumed. -/
def PrefixConstruction (C : ℕ) :=
  ∀ᶠ d in Filter.atTop, PrefixPaths (sampling (exponent C) (exponent_small C) d)
    (windowTime (exponent C) d) (conditionalRoot cavityR (exponent C) d)
    (workTail C (exponent C) d) (work (base d))

def StarConstruction (C : ℕ) :=
  ∀ K : ℝ, 1 ≤ K → ∀ᶠ d in Filter.atTop, ∀ x, ∀ I ∈ candidates d (star K d),
    StarPaths (sampling (exponent C) (exponent_small C) d) x I
      (windowTime (exponent C) d) (conditionalRoot cavityR (exponent C) d)
      (workTail C (exponent C) d) (work (base d)) (threshold (base d))

theorem from_constructions (C : ℕ) (early : PrefixConstruction C)
    (pairs : StarConstruction C) : JohnsonPinto :=
  from_cavity (by unfold exponent; positivity) (exponent_small C) (exponent_slow C)
    cavityA cavityR (eventual_law C) early pairs

end Response.Cube
