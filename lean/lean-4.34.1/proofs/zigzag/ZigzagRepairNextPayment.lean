module

public import ZigzagPlacementWindow
@[expose] public section

/-! Excluding the final overlap costs a further power through the
last consecutive placement ratio. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

open Filter
variable {V U : Block n} {P : Finset (Block n)} {z : ℝ} {c : ℕ}

theorem subterminal {x : ℕ} (xp : 0 < n) (hx : x ≤ n) (hb : 5 ≤ b)
    (room : (n:ℝ)/2 ≤ ((x-b:ℕ):ℝ)) (boost : ((x-b:ℕ):ℝ) * ((b-1+1:ℕ):ℝ) ≤ (2:ℝ)^((b-1)-6))
    {A B : ℝ} (two : placementTerm x b (b-1) 2 ≤ A)
    (top : placementTerm x b (b-1) (b-1) ≤ B) :
    (∑ j ∈ Ico 3 (b-1), placementTerm x b (b-1) j) ≤
      b * (A * (8*(b:ℝ)^2/n) + B * (4*(b:ℝ)*n/(2:ℝ)^b)) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast xp
  have dp : 0 < ((x-b:ℕ):ℝ) := by linarith
  have hxb : b < x := Nat.lt_of_sub_pos (Nat.cast_pos.mp dp)
  have ap : 0 ≤ A := le_trans (by unfold placementTerm; positivity) two
  have bp : 0 ≤ B := le_trans (by unfold placementTerm; positivity) top
  have left : placementTerm x b (b-1) 3 ≤ A * (8*(b:ℝ)^2/n) := by
    rw [show 3 = 2+1 by rfl,placementTerm_succ hxb (by omega)]
    refine mul_le_mul two ?_ (by unfold placementRatio; positivity) ap
    unfold placementRatio
    apply (div_le_div_iff₀ (by positivity) np).mpr
    have g : ((b-1-2:ℕ):ℝ) ≤ b := by exact_mod_cast (show b-1-2 ≤ b by omega)
    have h : ((b-2:ℕ):ℝ) ≤ b := by exact_mod_cast Nat.sub_le b 2
    calc
      _ ≤ (b:ℝ)*b*2^2*n := by gcongr
      _ ≤ 8*(b:ℝ)^2*(((2+1:ℕ):ℝ)*((n:ℝ)/2)) := by norm_num; nlinarith [show 0 ≤ (b:ℝ)^2*n by positivity]
      _ ≤ _ := by gcongr
  have right : placementTerm x b (b-1) (b-2) ≤ B * (4*(b:ℝ)*n/(2:ℝ)^b) := by
    have last : (2:ℝ)^b ≤ 4*(b:ℝ)*n*placementRatio x b (b-1) (b-2) := by
      unfold placementRatio
      rw [show b-(b-2) = 2 by omega, show b-1-(b-2) = 1 by omega,← mul_div_assoc]
      apply (le_div_iff₀ (by positivity)).mpr
      have l : ((b-2+1:ℕ):ℝ) ≤ b := by exact_mod_cast (show b-2+1 ≤ b by omega)
      have r : ((x-b:ℕ):ℝ) ≤ n := by exact_mod_cast (Nat.sub_le x b).trans hx
      calc
        _ ≤ (2:ℝ)^b * ((b:ℝ)*n) := by gcongr
        _ ≤ _ := by
          rw [show (2:ℝ)^b = (2:ℝ)^(b-2)*4 by
            rw [show (4:ℝ) = 2^2 by norm_num,← pow_add,Nat.sub_add_cancel (by omega)]]
          norm_num
          nlinarith only [show 0 ≤ (2:ℝ)^(b-2)*b*n by positivity]
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    refine (mul_le_mul_of_nonneg_left last (by unfold placementTerm; positivity)).trans ?_
    rw [mul_comm _ (placementRatio _ _ _ _),← mul_assoc,← placementTerm_succ hxb (by omega),
      show b-2+1=b-1 by omega]
    exact mul_le_mul_of_nonneg_right top (by positivity)
  refine (sum_le_sum (g:=fun _ => A*(8*(b:ℝ)^2/n)+B*(4*(b:ℝ)*n/(2:ℝ)^b)) (fun j hj => ?_)).trans ?_
  · have h := mem_Ico.mp hj
    exact (placementTerm_le_endpoints_between (lo:=3) (hi:=b-2) hxb (Nat.sub_le b 1)
      boost (by omega) h.1 (by omega) (by omega)).trans
        (max_le (left.trans (le_add_of_nonneg_right (by positivity)))
          (right.trans (le_add_of_nonneg_left (by positivity))))
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show b-1-3 ≤ b by omega)) (by positivity)


end Response.Zigzag.Replica.FibreRepair
