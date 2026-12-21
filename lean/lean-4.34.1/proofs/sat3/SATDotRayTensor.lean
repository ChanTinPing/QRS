module

public import SATDotRayFlux
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
@[expose] public section

/-! Tensorization of the finite input-to-output estimate. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom.Flux
open Finset
set_option maxHeartbeats 750000
variable {I J : Type} {S : Finset I} {T : Finset J} {K : I → I → ℝ} {L : J → J → ℝ} {g h : ℝ}

def op (S : Finset I) (K : I → I → ℝ) (x : I → ℝ) (j : I) :=
  ∑ i ∈ S, x i * K i j

def Stable (S : Finset I) (K : I → I → ℝ) (g : ℝ) :=
  ∀ x : I → ℝ, (∑ j ∈ S, (op S K x j)^2) ≤ g * ∑ i ∈ S, (x i)^2

def tensor (K : I → I → ℝ) (L : J → J → ℝ) (i j : I × J) :=
  K i.1 j.1 * L i.2 j.2

theorem Stable.tensorize (hK : Stable S K g) (hL : Stable T L h) (hg : 0 ≤ g) :
    Stable (S ×ˢ T) (tensor K L) (g*h) := by
  intro x
  let y := fun (i : I) => op T L (fun a => x (i,a))
  have he (j : I) (b : J) :
      op (S ×ˢ T) (tensor K L) x (j,b) = op S K (fun i => y i b) j := by
    unfold y op
    rw [sum_product]
    refine sum_congr rfl ?_
    intro i _
    rw [sum_mul]
    refine sum_congr rfl ?_
    intro a _
    dsimp only [tensor]
    ring
  rw [sum_product,sum_product,sum_comm]
  simp only [he]
  calc
    _ ≤ ∑ b ∈ T, g * ∑ i ∈ S, y i b ^ 2 :=
      sum_le_sum fun b _ => hK (fun i => y i b)
    _ = g * ∑ i ∈ S, ∑ b ∈ T, y i b ^ 2 := by rw [←mul_sum,sum_comm]
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hg
      rw [mul_sum]
      exact sum_le_sum fun i _ => hL (fun a => x (i,a))

theorem Stable.bilinear (hK : Stable S K g) (x y : I → ℝ) :
    (∑ j ∈ S, y j * op S K x j)^2 ≤ (∑ j ∈ S, y j ^ 2) * (g * ∑ i ∈ S, x i ^ 2) :=
  (sum_mul_sq_le_sq_mul_sq S y (op S K x)).trans
    (mul_le_mul_of_nonneg_left (hK x) (sum_nonneg (fun _ _ => sq_nonneg _)))

abbrev Quad := ℕ × ℕ × ℕ × ℕ
def box (m n : ℕ) := range m ×ˢ (range m ×ˢ (range m ×ˢ range n))
def four (v : ℝ) := tensor (H v) (tensor (H v) (tensor (H v) (H v)))

theorem four_bound {v : ℝ} (hv : 0 ≤ v ∧ v < 1) (m n : ℕ) :
    Stable (box m n) (four v) (gain v ^ 4) := by
  have h (i : ℕ) : Stable (range i) (H v) (gain v) := fun x => one_coordinate hv x i i
  have hp : 0 ≤ gain v := div_nonneg (by norm_num) (by nlinarith [hv.1,hv.2])
  rw [show gain v ^ 4 = gain v * (gain v * (gain v * gain v)) by ring]
  exact (h m).tensorize ((h m).tensorize ((h m).tensorize (h n) hp) hp) hp

theorem normal {v : ℝ} (hv : 0 ≤ v ∧ v < 1) :
    v^2*(1-v)^2*gain v^2 = r v ^ 2 := by
  have hd : 0 < 1-v^2 := by nlinarith [hv.1,hv.2]
  have ht : 0 < 1+v := by linarith [hv.1]
  unfold gain r
  field_simp
  ring

#print axioms four_bound
#print axioms normal
end Response.SATSign.Middle.NorthFinite.Atom.Flux

