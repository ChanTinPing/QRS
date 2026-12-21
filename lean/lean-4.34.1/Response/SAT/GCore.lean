module

public import Response.SAT.GAxis
public import Response.SAT.GTransport
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Frame
open ER (Law)
variable {ρ : Law} {w : Domain → ℝ} {a b : ℝ}

theorem scale_mem (ha : a ∈ Set.Ico (0:ℝ) 1) (hb : b ∈ Set.Ico (0:ℝ) 1) :
    a*b ∈ Set.Ico (0:ℝ) 1 :=
  ⟨mul_nonneg ha.1 hb.1,(mul_le_of_le_one_left hb.1 ha.2.le).trans_lt hb.2⟩

theorem u_mem (i : Domain) : 1-u i ∈ Set.Ico (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr i.1.property.2,sub_lt_self _ i.1.property.1⟩

def rowWt (ρ : Law) (z : ℕ × ℕ) := size z.1 * Green.coeffs ρ z.2
def basis (w : Domain → ℝ) (z : ℕ × ℕ) (i : Domain) :=
  (1-u i)^z.1 * (v i)^z.2/w i

set_option maxHeartbeats 600000 in
theorem core_series (h : Regular ρ) (w : Domain → ℝ) (i j : Domain) :
    HasSum (fun z => rowWt ρ z * basis w z i * basis w z j) (K ρ w i j) := by
  have ha := cube_series (scale_mem (u_mem i) (u_mem j))
  have hb := axis_series h (scale_mem i.2.property j.2.property)
  apply ((ha.mul hb (summable_mul_of_summable_norm ha.summable.norm
    hb.summable.norm)).div_const (w i*w j)).congr_fun
  intro z
  simp only [rowWt,basis,v,mul_pow,div_eq_mul_inv,mul_inv]
  ring

structure Gauge (w : Domain → ℝ) : Prop where
  lower : ∀ i, 1 ≤ w i * √(u i)^3

theorem Gauge.pos (g : Gauge w) (i : Domain) : 0 < w i := by
  have he := g.lower i
  by_contra! h
  linarith [mul_nonpos_of_nonpos_of_nonneg h (pow_nonneg (sqrt_nonneg (u i)) 3)]

theorem denom_le (i j : Domain) : √(u i)*√(u j) ≤ denom i j := by
  have hi : 0 < u i := i.1.property.1
  have hj : 0 < u j := j.1.property.1
  have ha := mul_nonneg (u_mem i).1 hj.le
  have hb := mul_nonneg (u_mem j).1 hi.le
  unfold denom
  nlinarith only [ha,hb,sq_nonneg (√(u i)-√(u j)),sq_sqrt hi.le,sq_sqrt hj.le]

theorem core_bound (hr : Regular ρ) (g : Gauge w) (i j : Domain) :
    |K ρ w i j| ≤ 2*total ρ := by
  have he := mul_le_mul (g.lower i) (g.lower j) zero_le_one
    (zero_le_one.trans (g.lower i))
  have hu := g.pos i
  have hv := g.pos j
  have hd : 0 < denom i j := sub_pos.mpr (scale_mem (u_mem i) (u_mem j)).2
  have hx : 1 ≤ denom i j^3*(w i*w j) := by
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (denom_le i j) 3) (mul_pos hu hv).le
    rw [mul_pow] at this
    linarith only [this,he]
  obtain ⟨hn,ha⟩ := axis_bounds hr (scale_mem (show v i ∈ Set.Ico (0:ℝ) 1 from i.2.property)
    (show v j ∈ Set.Ico (0:ℝ) 1 from j.2.property))
  unfold K core
  rw [abs_of_nonneg (by positivity),div_mul_eq_mul_div,div_div]
  exact (div_le_self (by positivity) hx).trans (mul_le_mul_of_nonneg_left ha (by norm_num))

theorem core_sym (ρ : Law) (w : Domain → ℝ) (i j : Domain) : K ρ w i j = K ρ w j i := by
  simp only [K,core,denom,mul_comm]

end Response.SAT.Frame
