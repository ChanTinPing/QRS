module

public import ZigzagLowSingleWindow
@[expose] public section

/-! The low product-law formulas at powers one and two control the
normalized first-moment loss from the weight cutoff. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue

def lowMarkedTerm {x b k : ℕ} (P : Finset (Block x)) (v : ℝ) : MarkedTerm x (Label x b) :=
  let θ := lowSingleField x k b (internal P).card v
  let γ := v*topTilt x k b
  ⟨internal P,fun _ => θ,fun _ => γ,γ*expected x b-(∑ _e ∈ ER.pairs x, θ)/2⟩

theorem lowMarkedTerm_add {x b k : ℕ} (P : Finset (Block x)) (u v : ℝ) :
    (lowMarkedTerm (b:=b) (k:=k) P u).pair (lowMarkedTerm (b:=b) (k:=k) P v) =
      lowMarkedTerm (b:=b) (k:=k) P (u+v) := by
  unfold lowMarkedTerm MarkedTerm.pair lowSingleField
  dsimp only
  rw [union_self]
  congr 1
  · funext e
    ring
  · funext D
    ring
  · simp only [sum_const,nsmul_eq_mul]
    ring

theorem lowMarkedTerm_mean {x b k : ℕ} (P : Finset (Block x)) (v : ℝ) :
    finiteMean (fun G => (lowMarkedTerm (b:=b) (k:=k) P v).weight (fun U => inside U.val) G) =
      lowSingleGraphMass (k:=k) (b:=b) P v := by
  unfold lowMarkedTerm MarkedTerm.weight finiteMean lowSingleGraphMass taggedGraphMass
  dsimp only
  rw [← mul_sum,sub_eq_add_neg,exp_add,neg_div]
  ring

theorem lowMarkedTerm_square {x b k : ℕ} (P : Finset (Block x)) (G : Graph x) :
    ((lowMarkedTerm (b:=b) (k:=k) P 1).weight (fun U => inside U.val) G)^2 =
      (lowMarkedTerm (b:=b) (k:=k) P 2).weight (fun U => inside U.val) G := by
  rw [pow_two,MarkedTerm.weight_mul,lowMarkedTerm_add]
  norm_num

theorem cutoffMean_loss {G : Type} [Fintype G] (W : G → ℝ) (wn : ∀ G, 0 ≤ W G) (H : ℝ) :
    finiteMean W-finiteMean (fun G => if W G ≤ exp H then W G else 0) ≤
      exp (-H)*finiteMean (fun G => (W G)^2) := by
  unfold finiteMean
  rw [← sub_div,← sum_sub_distrib,← mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro G _
  by_cases h : W G ≤ exp H
  · rw [ite_eq_left h,sub_self]
    positivity
  · rw [ite_eq_right h,sub_zero]
    have p := mul_le_mul_of_nonneg_left (le_of_not_ge h) (exp_pos (-H)).le
    rw [← exp_add,neg_add_cancel,exp_zero] at p
    have e := mul_le_mul_of_nonneg_right p (wn G)
    rw [one_mul,mul_assoc,← pow_two] at e
    exact e

end Response.Zigzag.Replica.FibreRepair
