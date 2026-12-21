module

public import SATDotPilotInt
public import SATDotRayPrimitive
public import Response.SATModel.Boundary
@[expose] public section
noncomputable section
namespace Response.SATModel.Field.Mesh.Ray.Pilot
open Finset Pack
open ER (Law)
open SATSign (orbitRows intNodeWeight intNodeRemainder)

set_option maxHeartbeats 1450000

theorem band {P : Law} (hp : P ∈ Box) {n j a b : ℕ} (h : valid n j a b) :
    (a:ℝ) ≤ 10^10*moment P j ∧ 10^10*moment P j ≤ (b:ℝ) := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hl,hm⟩,hx⟩,hr⟩,ha⟩,hb⟩ := h
  have hn (i : Fin 7) : 0 ≤ argument n j i := (Int.natCast_nonneg _).trans (hx i)
  have hmain := SATSign.intNode_L_one (low n) (order (aux n)) hl P
    (argument n j) (fun i k hik => hm i k hik) mid hx hn
  rw [show argument n j mid = (j:ℤ) by simp [argument], Int.cast_natCast,
    SATSign.mellin_plain_nat, abs_le] at hmain
  let g (i : Fin 7) :=
    moment P (argument n j i).toNat * (intNodeWeight 6 (argument n j) mid i:ℝ)
  have htotal : -(moment P (order (aux n)) * (R n j:ℝ)) ≤
      moment P j - ∑ i ∈ univ.erase mid, g i ∧
      moment P j - ∑ i ∈ univ.erase mid, g i ≤
      moment P (order (aux n)) * (R n j:ℝ) := hmain
  have hw (i : Fin 7) (hi : i ∈ univ.erase mid) :
      ((min (L n j i) (U n j i):ℚ):ℝ) ≤ 10^10 * g i ∧
      10^10 * g i ≤ ((max (L n j i) (U n j i):ℚ):ℝ) := by
    have hA := anchors hp (offset n i)
    have hi' : (argument n j i).toNat = order (offset n i) := by
      simp [argument, (mem_erase.mp hi).1]
    unfold L U g
    rw [hi', ← mul_assoc (10^10:ℝ)]
    push_cast
    rcases le_total 0 (intNodeWeight 6 (argument n j) mid i:ℝ) with h|h
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hA.1 h),
             (mul_le_mul_of_nonneg_right hA.2 h).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hA.2 h),
             (mul_le_mul_of_nonpos_right hA.1 h).trans (le_max_left _ _)⟩
  have lo := sum_le_sum (fun i hi => (hw i hi).1)
  have up := sum_le_sum (fun i hi => (hw i hi).2)
  rw [← mul_sum] at lo up
  have herr := mul_le_mul_of_nonneg_right (anchors hp (aux n)).2
    (show (0:ℝ) ≤ (R n j:ℝ) by exact_mod_cast hr)
  have cast_aux {x y : ℚ} (hxy : x ≤ y) : (x:ℝ) ≤ (y:ℝ) := by exact_mod_cast hxy
  have h₁ := cast_aux ha
  have h₂ := cast_aux hb
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_sum] at h₁ h₂
  constructor <;> linarith only [lo,up,herr,h₁,h₂,htotal.1,htotal.2]


theorem cell_bound {P : Law} (hp : P ∈ Box) (j : ℕ) :
    ((cell j).1:ℝ) ≤ 10^10*moment P j ∧ 10^10*moment P j ≤ ((cell j).2:ℝ) := by
  unfold cell
  dsimp only
  split
  · split
    next h => exact band hp h
    · exact wall_bound hp j
  · exact wall_bound hp j

theorem gap_bound (j : ℕ) (hj : j ≤ 12000) {P : Law} (hp : P ∈ Box) :
    10^20 * |moment P j ^ 2 - hit trial j| ≤ (gap j:ℝ) := by
  obtain ⟨h₁,h₂⟩ := cell_bound hp j
  have hl := pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 2
  have hu := pow_le_pow_left₀ (mul_nonneg (by norm_num) (moment_mem P j).1) h₂ 2
  have hr := tick_below j hj
  have up : (cell j).2^2 ≤ ticks j + gap j := by
    rw [add_comm,←Nat.sub_le_iff_le_add];exact le_max_left _ _
  have dn : ticks j+3 ≤ (cell j).1^2 + gap j := by
    rw [add_comm _ (gap j),←Nat.sub_le_iff_le_add];exact le_max_right _ _
  have up' : ((cell j).2:ℝ)^2 ≤ (ticks j:ℝ)+(gap j:ℝ) := by exact_mod_cast up
  have dn' : (ticks j:ℝ)+3 ≤ ((cell j).1:ℝ)^2 + (gap j:ℝ) := by exact_mod_cast dn
  rw [← abs_of_pos (by norm_num : (0:ℝ)<10^20),← abs_mul,abs_le]
  constructor <;> linarith only [hl,hu,up',dn',hr.cost,hr.under]


#print axioms gap_bound
end Response.SATModel.Field.Mesh.Ray.Pilot

