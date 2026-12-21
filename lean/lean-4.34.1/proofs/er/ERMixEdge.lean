module

public import ERMixEdgeScalar
public import ERMixMoments
@[expose] public section

/-! Affine errors vanish after conditioning on the two selectors. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical
open Response.ER.Reverse (avg_sub avg_right)
variable {k : ℕ} (G : Chart.Grid k) (hk : 2 ≤ k)

def dot (x y : G.D × G.X) := ∑ a, P G a x * P G a y
def bareDot (x y : G.D × G.X) := (k:ℝ) * (p G x * p G y)
def pair (f : G.D × G.X → G.D × G.X → ℝ) :=
  avg G.joint (fun x => avg G.joint (f x))

def edgeCost := pair G (fun x y => entropyMass ((1-dot G x y)/(1-bareDot G x y)))
def edgeBase := pair G (fun x y => -Real.log (1-bareDot G x y))

theorem dot_unit (x y : G.D × G.X) : dot G x y ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sum_nonneg fun a _ => mul_nonneg (P_unit G a x).1 (P_unit G a y).1,
   (sum_le_sum (fun a _ => mul_le_of_le_one_right (P_unit G a x).1
      (P_unit G a y).2)).trans (G.post x.2).sub⟩

include hk in
theorem inv_lt : 1/(k:ℝ) < 1 := by
  have h : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  exact (div_lt_one (zero_lt_one.trans h)).mpr h

include hk in
theorem bare_unit (x y : G.D × G.X) : bareDot G x y ∈ Set.Icc (0:ℝ) (1/(k:ℝ)) := by
  have ke : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  refine ⟨mul_nonneg (by positivity) (mul_nonneg (p_unit G x).1 (p_unit G y).1),?_⟩
  unfold bareDot
  rw [← mul_assoc]
  apply le_trans _ (p_unit G y).2
  refine mul_le_of_le_one_left (p_unit G y).1 ?_
  exact (mul_le_mul_of_nonneg_left (p_unit G x).2 (Nat.cast_nonneg k)).trans_eq
    (mul_div_cancel₀ _ ke)

theorem affine (f : ℝ → ℝ) :
    pair G (fun x y => f (bareDot G x y) * (dot G x y - bareDot G x y)) = 0 := by
  unfold pair
  simp only [G.avg_pair,bareDot,p]
  conv_lhs =>
    arg 2
    ext i
    rw [Probe.swap]
  simp only [Probe.scale,avg_sub,avg_const,dot,avg_sum,avg_right,cal]
  simp [mul_comm]

include hk in
theorem edge_lower :
    pair G (fun x y => gain (dot G x y)) - pair G (fun x y => gain (bareDot G x y))
      ≤ edgeCost G := by
  rw [← add_zero (_-_),← affine G (fun y => Real.log (1-y) - 1/(1-y))]
  unfold edgeCost pair
  simp only [←Probe.add,←avg_sub]
  exact Probe.mono _ fun x => Probe.mono _ fun y =>
    gain_edge_lb (dot_unit G x y).2 ⟨(bare_unit G hk x y).1,
      (bare_unit G hk x y).2.trans_lt (inv_lt hk)⟩

include hk in
theorem edge_compl :
    edgeBase G - edgeCost G ≤
    (pair G (dot G) - pair G (fun x y => gain (dot G x y))) * (1/(1-1/(k:ℝ))) := by
  rw [← add_zero ((_ - _) * _),← affine G (fun y => -Real.log (1-y)/(1-y))]
  unfold edgeBase edgeCost pair
  simp only [←Probe.add,←avg_right,←avg_sub]
  exact Probe.mono _ fun x => Probe.mono _ fun y =>
    gain_edge_compl (dot_unit G x y) (bare_unit G hk x y).2 (inv_lt hk)

#print axioms edge_lower
#print axioms edge_compl
end Response.ERLower.Mixed
