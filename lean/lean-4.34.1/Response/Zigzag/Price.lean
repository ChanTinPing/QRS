module

public import Response.Zigzag.Tilt
public import Response.Zigzag.Share
@[expose] public section
open Real Filter
open scoped Topology
noncomputable section
namespace Response.Zigzag.Tilt
variable {u b : ℕ → ℕ}

theorem d_id (n b : ℕ) : d b * expected n b = (n.descFactorial b : ℝ) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,d,expected]
  field_simp

theorem falling {p : ℝ} (h : Peak u b p) :
    OrderAt u (fun i => ((u i).descFactorial (b i) : ℝ) / (u i:ℝ)^(b i)) 0 := by
  let x i := ((u i-b i : ℕ):ℝ)/u i
  have hx : Tendsto x atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := (1:ℝ))).sub h.little
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards [h.lt,(OrderAt.base h.large).pos] with i hi hp
    unfold x
    rw [Nat.cast_sub hi.le,sub_div,div_self hp.ne']
  have he : OrderAt u (fun i => x i ^ b i) 0 := by
    have ha := hx.eventually (lt_mem_nhds (zero_lt_one' ℝ))
    refine ⟨ha.mono fun i hi => pow_pos hi _,?_⟩
    have hb := h.size.mul (hx.log one_ne_zero)
    rw [log_one,mul_zero] at hb
    apply hb.congr
    intro i
    rw [log_pow,div_mul_eq_mul_div]
  apply squeeze_order h.large he
  filter_upwards [(OrderAt.base h.large).pos] with i hi
  have hm : (u i-b i)^(b i) ≤ (u i).descFactorial (b i) :=
    (Nat.pow_le_pow_left (by omega : u i-b i ≤ u i+1-b i) _).trans
      (Nat.pow_sub_le_descFactorial _ _)
  unfold x
  rw [div_pow]
  constructor
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hm) (by positivity)
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.descFactorial_le_pow (u i) (b i))

def price (n b : ℕ) := (n:ℝ)/(4*b) * floorPrice * (d b / (n:ℝ)^b)

theorem price_rate {p : ℝ} (h : Peak u b p) : OrderAt u (fun i => price (u i) (b i)) (1-p) := by
  have hh := (((OrderAt.base h.large).div
    ((OrderAt.fixed h.large (show (0:ℝ)<4 by norm_num)).mul h.small)).mul
      (OrderAt.fixed h.large floor_pos)).mul ((falling h).div h.amount)
  norm_num only [zero_add,sub_zero,zero_sub,add_neg_cancel] at hh
  rw [show (1:ℝ)-p = 1 + -p by ring]
  apply hh.cong
  filter_upwards [h.amount.pos] with i hi
  rw [price,← d_id]
  congr 1
  field_simp
theorem rate (h : Peak u b) : OrderAt u (fun i => price (u i) (b i)) 0 := by
  simpa using price_rate h
end Response.Zigzag.Tilt
