module

public import ERMixInput
public import Response.ER.Priced
public import Response.ER.Transversal
@[expose] public section

/-! Elementary posterior moment bounds without colour symmetry. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical

open Response.ER.Reverse (avg_sub avg_right)

theorem avg_cs {X : Type} [Fintype X] (u : Probe.Law X) (f g : X → ℝ) :
    avg u (fun z => f z * g z) ^ 2 ≤ avg u (fun z => f z * f z) * avg u (fun z => g z * g z) := by
  have h := Probe.mono u (f := fun x => avg u (fun y => 2 * (f x * g x) * (f y * g y)))
    (g := fun x => avg u (fun y => f x * f x * (g y * g y) + g x * g x * (f y * f y)))
    fun x => Probe.mono u fun y => by nlinarith [sq_nonneg (f x * g y - g x * f y)]
  simp only [Probe.add,Probe.scale,avg_right] at h
  nlinarith

variable {k : ℕ} (G : Chart.Grid k) (hk : 2 ≤ k)
theorem P_unit (a : Fin k) (z : G.D × G.X) : P G a z ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(G.post z.2).nn a, (G.post z.2).le a⟩

theorem p_unit (z : G.D × G.X) : p G z ∈ Set.Icc (0:ℝ) (1/(k:ℝ)) :=
  ⟨div_nonneg (sub_nonneg.mpr (G.base z.1).property.2) (by positivity),
   div_le_div_of_nonneg_right (sub_le_self _ (G.base z.1).property.1) (by positivity)⟩

theorem avg_P (a : Fin k) : avg G.joint (P G a) = avg G.joint (p G) := by
  rw [G.avg_pair,G.avg_pair]
  simp only [cal,p,avg_const]

include hk in
theorem r_eq : r G = 1 - avg G.u G.bare := by
  rw [r,G.avg_pair]
  simp only [p,avg_const]
  rw [← Probe.scale]
  have ke : (k:ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  simp only [mul_div_cancel₀ _ ke,avg_sub,avg_const]

include hk in
theorem r_unit : r G ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨mul_nonneg (by positivity) (Probe.nonneg _ (fun z => (p_unit G z).1)),?_⟩
  rw [r_eq G hk]
  exact sub_le_self _ (Probe.nonneg _ fun j => (G.base j).property.1)

theorem t_symm (a b : Fin k) : t G a b = t G b a := by
  simp only [t,mul_comm]

theorem t_sq (a b : Fin k) : t G a b ^ 2 ≤ t G a a * t G b b := by
  unfold t
  rw [mul_pow,mul_mul_mul_comm (k:ℝ) _ (k:ℝ),←sq]
  exact mul_le_mul_of_nonneg_left (avg_cs _ _ _) (sq_nonneg _)

theorem t_nn (a b : Fin k) : 0 ≤ t G a b := by
  exact mul_nonneg (by positivity) (Probe.nonneg _ fun z =>
    mul_nonneg (P_unit G a z).1 (P_unit G b z).1)

include hk in
theorem t_row (a : Fin k) : ∑ b, t G a b ≤ 1 := by
  simp only [t,← mul_sum,← avg_sum]
  apply le_trans _ (r_unit G hk).2
  rw [r,← avg_P G a]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Probe.mono
  intro z
  exact mul_le_of_le_one_right (P_unit G a z).1 (G.post z.2).sub

include hk in
theorem t_unit (a b : Fin k) : t G a b ∈ Set.Icc (0:ℝ) 1 :=
  ⟨t_nn G a b,(single_le_sum (f := t G a) (fun i _ => t_nn G a i) (mem_univ b)).trans
    (t_row G hk a)⟩

include hk in
theorem t_half (a b : Fin k) (hne : a ≠ b) : t G a b ≤ 1/2 := by
  have h : 4 * t G a b ≤ r G + r G := by
    rw [t,mul_left_comm,r,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    conv_rhs => lhs; rw [← avg_P G a]
    conv_rhs => rhs; rw [← avg_P G b]
    rw [← Probe.scale,← Probe.add]
    apply Probe.mono
    intro z
    have h := sum_le_sum_of_subset_of_nonneg (f := (G.post z.2).p)
      (subset_univ ({a,b} : Finset (Fin k))) (fun i _ _ => (G.post z.2).nn i)
    rw [sum_pair hne] at h
    have hs : P G a z + P G b z ≤ 1 := h.trans (G.post z.2).sub
    nlinarith [(P_unit G a z).1,(P_unit G b z).1,sq_nonneg (P G a z - P G b z)]
  linarith [(r_unit G hk).2]

end Response.ERLower.Mixed
