module

public import ZigzagRepairNextTrial
@[expose] public section

/-! The exact fibre transfer needs only an upper bound on the retained
density and an L² approximation to one. In particular monotonicity of
the truncated weights is not needed. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

variable {G : Graph n} {K r : ℕ} {room : Block n → Prop} {ε t δ : ℝ}

def Budget (G : Graph n) (b K : ℕ) (room : Block n → Prop) (ε : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (a : I → Trial G b K room) (c : I → ℝ) (z : Graph n → ℝ),
    (∀ i, 0 ≤ c i) ∧ (∑ i, c i) = 1 ∧
    (∀ X, z X ≤ 2 * ∑ i, c i * (a i).density X) ∧
    finiteMean (fun X => (1 - z X)^2) ≤ ε

theorem mean_of_approximation {I J : Type} [Fintype I] [Fintype J]
    (a : I → J → ℝ) (c : I → ℝ) (z f : J → ℝ) (nn : ∀ i, 0 ≤ c i) (mass : ∑ i, c i = 1)
    (dom : ∀ X, z X ≤ 2 * ∑ i, c i * a i X)
    (accuracy : finiteMean (fun X => (1 - z X)^2) ≤ ε)
    (unit : ∀ X, 0 ≤ f X ∧ f X ≤ 1)
    (small : ∀ i, finiteMean (fun X => a i X * f X) ≤ δ) :
    finiteMean f ≤ 4*ε + 4*δ := by
  have mix : finiteMean (fun X => (∑ i, c i * a i X) * f X) ≤ δ := by
    calc
      _ = ∑ i, c i * finiteMean (fun X => a i X * f X) := by
        unfold finiteMean
        simp only [sum_mul, mul_assoc, ← mul_div_assoc, mul_sum, sum_div]
        rw [sum_comm]
      _ ≤ ∑ i, c i * δ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (small i) (nn i)
      _ = δ := by rw [← sum_mul,mass,one_mul]
  have point (X : J) : f X ≤ 4*(1-z X)^2+4*((∑ i, c i * a i X)*f X) := by
    obtain ⟨h₀,h₁⟩ := unit X
    nlinarith only [sq_nonneg (1-z X),sq_nonneg (z X+f X-1),
      mul_nonneg h₀ (sub_nonneg.mpr h₁),mul_le_mul_of_nonneg_right (dom X) h₀]
  refine le_trans (div_le_div_of_nonneg_right (sum_le_sum fun X _ => point X)
    (Nat.cast_nonneg _)) ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,add_div,mul_div_assoc,mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left accuracy (by norm_num))
    (mul_le_mul_of_nonneg_left mix (by norm_num))

theorem Budget.bound (hb : 2 ≤ b) (h : Budget G b K room ε) (hr : t ≤ (r:ℝ)+1)
    (hd : TailBound (seen G b) room t δ) :
    (((fibre (seen G b)).filter (fun H => K+r < chi H)).card:ℝ) ≤
      (fibre (seen G b)).card * (4*ε+4*δ) := by
  obtain ⟨I,fi,a,c,z,nn,mass,dom,acc⟩ := h
  have hg : (fibre (seen G b)).Nonempty := ⟨G,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  rw [mul_comm,← div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hg))]
  have same := graphTest_mean (seen G b) (fun H => K+r < chi H)
  refine le_trans (le_of_eq (Eq.trans ?_ same.symm)) ?_
  · congr 3
    ext H
    simp only [mem_filter]
  exact mean_of_approximation (fun i => (a i).density) c z _ nn mass dom acc
    (graphTest_unit _ hg _) (fun i => (a i).mean_le hb hr hd)

#print axioms Budget.bound

end Response.Zigzag.Replica.FibreRepair
