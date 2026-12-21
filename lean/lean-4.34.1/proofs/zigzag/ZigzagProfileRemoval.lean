module

public import ZigzagProfileScale
@[expose] public section

/-! Control the class-size shift after removing the selected matching.
The increase in the gap is compensated by log(n/x) in the score. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Tilt FibreRepair.Witness
variable {n b k s t x j : ℕ} {G D : ℝ}

structure Removal (n b k s t x j : ℕ) : Prop where
  budget : Bracket n b k
  live : 0 < j
  fit : j+s+t = k
  sites : x+s*b+t*(b+1) = n
  one : 20*s*b ≤ n
  two : 10000*t*(b+1) ≤ n

def fullGap (n b k : ℕ) := (b:ℝ) - n/(k:ℝ)
def removedGap (b x j : ℕ) := (b:ℝ)-1 - x/(j:ℝ)

theorem Removal.bounds (h : Removal n b k s t x j) :
    0 < x ∧ x ≤ n ∧ (n:ℝ) ≤ 1.053*x ∧
      (s:ℝ) ≤ 0.05*k ∧ (t:ℝ) ≤ 0.0001*k ∧ (k:ℝ) ≤ 1.053*j := by
  have he : (x:ℝ)+s*(b:ℝ)+t*(b+1:ℝ) = n := by exact_mod_cast h.sites
  have hs : 20*(s:ℝ)*b ≤ n := by exact_mod_cast h.one
  have ht : 10000*(t:ℝ)*(b+1:ℝ) ≤ n := by exact_mod_cast h.two
  have hj : (j:ℝ)+s+t = k := by exact_mod_cast h.fit
  have hp := h.budget.pos
  have hb : (50:ℝ) ≤ b := by exact_mod_cast h.budget.size
  have hl : (s:ℝ) ≤ 0.05*k := by
    apply le_of_mul_le_mul_right _ (show 0 < (b:ℝ) by linarith)
    linarith only [hs,h.budget.high,hp]
  have hu : (t:ℝ) ≤ 0.0001*k := by
    apply le_of_mul_le_mul_right _ (show 0 < (b:ℝ) by linarith)
    linarith only [ht,h.budget.high,hp,Nat.cast_nonneg (α:=ℝ) t]
  have hn : (0:ℝ) < n := by nlinarith only [h.budget.low,hp,hb]
  have hx : (n:ℝ) ≤ 1.053*x := by linarith only [hs,ht,he,hn]
  exact ⟨Nat.cast_pos.mp (show (0:ℝ)<x by linarith only [hx,hn]),
    by have := h.sites; omega,hx,hl,hu,by linarith only [hj,hl,hu,hp]⟩

theorem Removal.shift (h : Removal n b k s t x j) :
    (removedGap b x j + 1 - fullGap n b k) * j =
    fullGap n b k * s + (fullGap n b k + 1)*t := by
  have he : (x:ℝ)+s*(b:ℝ)+t*(b+1:ℝ) = n := by exact_mod_cast h.sites
  have hj : (j:ℝ)+s+t = k := by exact_mod_cast h.fit
  have hh := div_mul_cancel₀ (n:ℝ) h.budget.pos.ne'
  have hl := div_mul_cancel₀ (x:ℝ) (show (j:ℝ) ≠ 0 by exact_mod_cast h.live.ne')
  unfold removedGap fullGap
  linear_combination -he + hh - hl + ((n:ℝ)/k)*hj

#print axioms Removal.bounds
#print axioms Removal.shift
end Response.Zigzag.Replica.Profile
