module

public import Response.SAT.GLens
public import Response.SAT.GPanel
@[expose] public section
open MeasureTheory Real Finset
noncomputable section
namespace Response.SAT.Frame
open ER (Law UnitInterval)
variable {ρ : Law} {cap : ℕ → ℝ} {k : ℕ}

def poly (cap : ℕ → ℝ) (k : ℕ) (y : ℝ) :=
  ∑ i ∈ Finset.range k, (coeff i / cap i)*y^i

theorem poly_cont (cap : ℕ → ℝ) (k : ℕ) : Continuous (poly cap k) := by
  unfold poly; fun_prop

theorem poly_average (hp : ∀ i < k, 0 < cap i)
    (hu : ∀ i < k, Green.coeffs ρ i ≤ cap i) :
    Average ρ five (poly cap k) := by
  intro y hy
  have he (i : ℕ) : (∫ Z, Z.val*(coeff i/cap i*(y*Z.val)^i) ∂ρ.toMeasure) =
      Green.coeffs ρ i*(coeff i/cap i*y^i) := by
    unfold Green.coeffs Shape.prior
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with Z
    rw [mul_pow,pow_succ]
    ring
  simp only [poly,mul_sum]
  rw [integral_finsetSum]
  · have hh := five_series hy
    refine le_trans ?_ ((hh.summable.sum_le_tsum (Finset.range k)
      (fun i _ => mul_nonneg (coeff_nn i) (pow_nonneg hy.1 _))).trans_eq hh.tsum_eq)
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [he,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hy.1 i)
    have hc := hp i hi'
    rw [← mul_div_assoc,div_le_iff₀ hc,mul_comm (Green.coeffs ρ i)]
    exact mul_le_mul_of_nonneg_left (hu i hi') (coeff_nn i)
  intro i _
  exact compact_int (by fun_prop)

theorem priced {d : ℝ} {ν : ChannelLaw} (hd : 0 ≤ d)
    (hr : Regular ρ) (hn : Calibrated ρ ν) (h : Shape.Four ρ) (ht : Green.Tested d ρ)
    (hp : ∀ i < k, 0 < cap i) (hu : ∀ i < k, Green.coeffs ρ i ≤ cap i)
    (hf : Rows (armPair d ν) d five (poly cap k)) :
    Reflection.Prices d (End.full ρ) ν :=
  prices hd hr hn h ht profile_five.gauge
    (profile_five.budget hd ((hn.arm d).safe (hr.safe_arm d)) (poly_cont cap k) hf
      (poly_average hp hu))
end Response.SAT.Frame
#print axioms Response.SAT.Frame.priced