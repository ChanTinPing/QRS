module

public import SATTaggedPrefix
@[expose] public section

/-! Pricing the first two intensity coordinates by their rectangle,
and all higher ones by the second intensity times a prefix score. -/
namespace Response.SATSign.Tagged.Packing
open Response.SAT Set Finset
open Response.SATModel.Boundary (rate rate_pos)

def edgePrice (c : ℤ) (l h : ℕ) : ℤ := c * (if 0 ≤ c then (h:ℤ) else l)

theorem edge_le (c : ℤ) {l h S : ℕ} {x : ℝ}
    (hx : x ∈ Icc ((l:ℝ)/S) ((h:ℝ)/S)) :
    (c:ℝ)*x ≤ (edgePrice c l h:ℝ)/S := by
  rw [edgePrice,Int.cast_mul,mul_div_assoc]
  split
  next hc => rw [Int.cast_natCast]; exact mul_le_mul_of_nonneg_left hx.2 (by exact_mod_cast hc)
  next hc => rw [Int.cast_natCast]; exact mul_le_mul_of_nonpos_left hx.1 (by exact_mod_cast le_of_not_ge hc)

def firstPrice (c : ℕ → ℤ) (a A t T n : ℕ) : ℤ :=
  edgePrice (c 0) a A + edgePrice (c 1) t T + ceilingSum c 2 n * T

theorem Rprice {Γ : ChannelLaw} (c : ℕ → ℤ) (n : ℕ) {a A t T S : ℕ}
    (ha : R Γ 0 ∈ Icc ((a:ℝ)/S) ((A:ℝ)/S))
    (ht : R Γ 1 ∈ Icc ((t:ℝ)/S) ((T:ℝ)/S)) :
    ∑ i ∈ range (n+2), (c i:ℝ) * R Γ i ≤ (firstPrice c a A t T n:ℝ)/S := by
  have h₃ := prefix_mono c 2 n (R Γ) (Ranti Γ)
    (fun i => highBlueR_nonneg rate_pos.le Γ _ _) ((Ranti Γ (by decide : 1 ≤ 2)).trans ht.2)
  rw [firstPrice,Int.cast_add,Int.cast_add,Int.cast_mul,Int.cast_natCast,
    add_div,add_div,mul_div_assoc,sum_range_succ',sum_range_succ']
  rw [show (fun i => (c (i+1+1):ℝ)*R Γ (i+1+1)) = (fun i => (c (2+i):ℝ)*R Γ (2+i)) by
    funext i;rw [show i+1+1=2+i by omega]]
  simp only [zero_add]
  linarith only [h₃,edge_le (c 0) ha,edge_le (c 1) ht]

#print axioms Rprice
end Response.SATSign.Tagged.Packing