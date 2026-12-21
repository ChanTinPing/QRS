module

public import Response.SAT.GLayer
@[expose] public section
open MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Response.SAT.Frame
open ER (UnitInterval)

def toll (d : ℝ) (n : ℕ) := (max d 0)^(n+1)/((n+1).factorial : ℝ)
theorem toll_nn (d : ℝ) (n : ℕ) : 0 ≤ toll d n := by unfold toll; positivity

theorem toll_sum (d x : ℝ) :
    HasSum (fun n => toll d n*x^(n+1)) (exp (max d 0*x)-1) := by
  have hh := (hasSum_nat_add_iff' 1).mpr
    (NormedSpace.expSeries_div_hasSum_exp (max d 0*x))
  rw [← Real.exp_eq_exp_ℝ] at hh
  simp only [Finset.sum_range_one,Nat.factorial_zero,Nat.cast_one,pow_zero,div_one] at hh
  apply hh.congr_fun
  intro n
  unfold toll
  rw [mul_pow]
  ring

def extra (d : ℝ) (P : Scalar) : Scalar :=
  Measure.sum (fun n => ENNReal.ofReal (toll d n) • layer P (n+1))

variable {P : Scalar} [IsFiniteMeasure P] {d : ℝ}

instance (d : ℝ) (P : Scalar) [IsFiniteMeasure P] : IsFiniteMeasure (extra d P) := by
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ) ≠ 0)).mp
  refine integrable_sum_measure (fun j => (integrable_const _).smul_measure ENNReal.ofReal_ne_top) ?_
  apply (toll_sum d (P.real Set.univ)).summable.congr
  intro j
  rw [integral_smul_measure,ENNReal.toReal_ofReal (toll_nn _ _)]
  simp [layer_mass]

theorem extra_live (h : LiveAt P) (d : ℝ) : LiveAt (extra d P) :=
  Measure.ae_sum_iff.mpr fun n => Measure.ae_smul_measure (h.layer_pos (n+1)) _

theorem extra_apply (hd : 0 ≤ d) {f : UnitInterval → ℝ} (hf : Character f) :
    (∫ x, f x ∂extra d P) = exp (d*(∫ x, f x ∂P))-1 := by
  have hs : Integrable f (extra d P) := compact_int hf.cont
  unfold extra at hs
  have ht := toll_sum d (∫ x, f x ∂P)
  rw [max_eq_left hd] at ht
  apply (hasSum_integral_measure hs).unique
  apply ht.congr_fun
  intro n
  rw [integral_smul_measure,ENNReal.toReal_ofReal (toll_nn _ _),hf.pow]
  rfl

theorem extra_mass (hd : 0 ≤ d) :
    (extra d P).real Set.univ = exp (d*P.real Set.univ)-1 := by
  simpa [powAt] using extra_apply (P := P) hd (pow_char 0)
end Response.SAT.Frame