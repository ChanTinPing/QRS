module

public import ZigzagProfileCore
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Tilt FibreRepair.Witness
variable {u B : ℕ → ℕ} {a : ℝ} {n b i x : ℕ}

def localCore (n b x : ℕ) := core n b + (log n - log x)

theorem slope_formula (hib : i ≤ b-1) (hb : 1 ≤ b) :
    score x i - (localCore n b x - ((b-1-i:ℕ):ℝ)*log 2/2)*i =
    Lfac i - i*(log b - 1) + log x - i*log 2/2 := by
  change log (x:ℝ) + log (d i) - i*(log x-1) - _ = _
  rw [class_log,Nat.cast_sub hib,Nat.cast_sub hb,Nat.cast_one]
  unfold localCore core
  ring

structure ScaleFits (b x : ℕ) : Prop where
  size : 6001 ≤ b
  short : ((slack b:ℝ)+1) ≤ 0.0002*b
  logSize : log b+1 ≤ 0.0002*b
  lo : b*log 2/2 - 0.0002*b ≤ log x
  hi : log x ≤ b*log 2/2 + 0.0002*b

theorem slope_bounds (h : ScaleFits b x) (hi : 1 ≤ i) (hib : i ≤ b-1) (hl : b-1 ≤ i+slack b)
    (n : ℕ) :
    |score x i - (localCore n b x - ((b-1-i:ℕ):ℝ)*log 2/2)*i| ≤ 0.001*i := by
  have hb := h.size
  rw [slope_formula hib (by omega)]
  have ht : (b:ℝ) ≤ i + (slack b:ℝ) + 1 := by exact_mod_cast (show b ≤ i+slack b+1 by omega)
  have hu : (i:ℝ) ≤ b := by exact_mod_cast (show i ≤ b by omega)
  have hd := Lfac_at i (a:=(b:ℝ)) (by positivity)
  have hs := Lfac_upper i
  unfold mainTerm at hs
  have hv := log_le_log (by positivity) hu
  have he := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) i)
  have hm := mul_le_mul_of_nonneg_left log_two_lt_d9.le (sub_nonneg.mpr hu)
  rw [abs_le]
  constructor
  · linarith only [h.short,ht,hd,h.lo,mul_le_mul_of_nonneg_right hu base_pos.le]
  linarith only [hs,hv,he,h.logSize,hm,ht,h.short,h.hi]

#print axioms slope_bounds
end Response.Zigzag.Replica.Profile
