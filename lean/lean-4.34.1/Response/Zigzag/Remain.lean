module

public import Response.Zigzag.Price
public import Response.Zigzag.Bracket
@[expose] public section
open Filter Real Finset
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Tilt
variable {n b t m : ℕ} {K : ℝ}

def remnant (n b t : ℕ) := n - t*(b+1)
def narrow (n b : ℕ) (K : ℝ) := Bracket n b K ∧ (b-4:ℝ)*K ≤ n

theorem residual (h : narrow n b K) (ht : 20*t*(b+1) ≤ n) :
    Bracket (remnant n b t) b (K-t) := by
  have hb := h.1.size
  have hx : (50:ℝ) ≤ b := by exact_mod_cast hb
  have hn : 20 * (t:ℝ) * (b+1) ≤ n := by exact_mod_cast ht
  have hh := h.1.high
  have hp := h.1.pos
  have hu : 6*t ≤ K := by
    apply le_of_mul_le_mul_right _ (show 0 < (b:ℝ) by linarith)
    linarith [Nat.cast_nonneg (α := ℝ) t,show 0 ≤ (t:ℝ)*b by positivity]
  have he : (remnant n b t:ℝ) = n - (t:ℝ)*(b+1) := by
    unfold remnant
    rw [Nat.cast_sub (by nlinarith : t*(b+1) ≤ n)]
    push_cast
    rfl
  exact ⟨hb,by linarith,by linarith [h.2],by linarith [Nat.cast_nonneg (α := ℝ) t]⟩

theorem price_le (hb : 1 ≤ b) (hm : 0 < m) (hn : m ≤ n) : price n b ≤ price m b := by
  have H (x : ℕ) (hx : 0 < x) :
      price x b = floorPrice * d b / (4*b*(x:ℝ)^(b-1)) := by
    unfold price
    have he : (x:ℝ)^b = (x:ℝ)^(b-1)*x := by
      rw [← pow_succ, Nat.sub_add_cancel hb]
    rw [he]
    field_simp
  rw [H n (hm.trans_le hn), H m hm]
  have := floor_pos
  have := d_pos b
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn) _) (by positivity))
end Response.Zigzag.Tilt
