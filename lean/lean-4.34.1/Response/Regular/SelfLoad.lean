module

public import Response.Regular.SelfPartition
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Response.Regular.SelfClass

variable {W V Ω : Type} [DecidableEq W] [Fintype V] {U Q : Finset W} {t : Finset Ω}
    {r : Ω → W → W} (D : SelfClass U t r) (src : W → V) (R : W → W → Prop)

def Load (src : W → V) (R : W → W → Prop) (Q : Finset W) (w : W → ℝ) (i j : W) :=
  if R i j then ∑ a ∈ sockets src Q (src j), w a else 0

def Light (src : W → V) (R : W → W → Prop) (Q : Finset W) (w : W → ℝ) :=
  ∀ i ∈ Q, (∑ j ∈ Q, Load src R Q w i j) ≤ Q.card/4 * w i

omit [Fintype V] [DecidableEq W] in
theorem load_nn {w : W → ℝ} (pos : ∀ i, 0 ≤ w i) (i j : W) :
    0 ≤ Load src R Q w i j := by
  unfold Load
  split
  · exact sum_nonneg fun a _ => pos a
  · exact le_rfl

omit [Fintype V] in
theorem payment {w : W → ℝ} (pos : ∀ i, 1 ≤ w i) (light : Light src R Q w)
    (sub : U ⊆ Q) (many : Q.card + 2 ≤ 2*U.card) {i : W} (hi : i ∈ U)
    {c : ℝ} (nc : 0 ≤ c) :
    (∑ j ∈ U.erase i, (1 + Load src R Q w i j * c)) ≤
      ((U.card:ℝ)-1) * (w i * (1+c/2)) := by
  have t := (sum_le_sum_of_subset_of_nonneg ((erase_subset i U).trans sub)
    (fun j _ _ => load_nn src R (fun a => (zero_le_one.trans (pos a))) i j)).trans
    (light i (sub hi))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_mul,card_erase_of_mem hi,
    Nat.cast_sub (card_pos.mpr ⟨i,hi⟩),Nat.cast_one]
  have z : ((Q.card:ℝ)+2) ≤ 2*U.card := by exact_mod_cast many
  have a : 0 ≤ (U.card:ℝ)-1 := by linarith only [z,Nat.cast_nonneg (α:=ℝ) Q.card]
  have b := mul_le_mul_of_nonneg_right
    (show (Q.card:ℝ)/4 ≤ ((U.card:ℝ)-1)/2 by linarith only [z])
    (zero_le_one.trans (pos i))
  linarith only [mul_le_mul_of_nonneg_right (t.trans b) nc,
    mul_le_mul_of_nonneg_left (pos i) a]

end Response.Regular.SelfClass
