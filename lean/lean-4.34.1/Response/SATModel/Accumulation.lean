module

public import Response.SATModel.TariffKey
public import Response.SATModel.Reflected
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology


def realMass (w : ℕ → ℤ) (i : ℕ) : ℝ := (w i:ℝ) / cash
def carry (w : ℕ → ℤ) (k n : ℕ) : ℝ :=
  (paint k (drip w k n).1:ℝ)/(cash:ℝ)^2
def actualFee (w : ℕ → ℤ) (k n : ℕ) : ℝ :=
  ((drip w k n).2:ℝ)/(cash:ℝ)^3

theorem carry_add (w : ℕ → ℤ) (k n : ℕ) :
    |carry w k (n+1) - ((carry w k n + realMass w n * ((key k n:ℝ)/cash)) *
      (position k).val)| ≤ 1/10^50 := by
  have he : ((drip w k (n+1)).1:ℝ)/(cash:ℝ)^2 =
      carry w k n + realMass w n * ((key k n:ℝ)/cash) := by
    rw [drip]
    simp only [carry,realMass,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    ring
  rw [←he]
  exact painted _ _

theorem fee_add (w : ℕ → ℤ) (k n : ℕ) :
    actualFee w k (n+1) = actualFee w k n + realMass w n *
      (2*carry w k n + realMass w n*((key k n:ℝ)/cash)) := by
  unfold actualFee
  rw [drip]
  simp only [carry,realMass,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
  ring

theorem carry_round {x y z r e f g a : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hw : |z| ≤ 2) (hx : |x-y| ≤ a/10^49)
    (he : |e-f| ≤ 1/10^50) (hg : |g-(x+z*e)*r| ≤ 1/10^50) :
    |g-(y+z*f)*r| ≤ (a+1)/10^49 := by
  apply (abs_sub_le _ ((x+z*e)*r) _).trans
  rw [←sub_mul,show x+z*e-(y+z*f)=x-y+z*(e-f) by ring,
    abs_mul,abs_of_nonneg hr.1]
  have hu := (abs_add_le (x-y) (z*(e-f))).trans (add_le_add hx
    ((abs_mul _ _).le.trans (mul_le_mul hw he (abs_nonneg _) (by norm_num))))
  apply (add_le_add hg ((mul_le_of_le_one_right (abs_nonneg _) hr.2).trans hu)).trans
  linarith

theorem fee_round {x y z e f q p a : ℝ} (ha : a ≤ 861) (hw : |z| ≤ 2)
    (hx : |x-y| ≤ a/10^49) (he : |e-f| ≤ 1/10^50) (hq : |q-p| ≤ a/10^45) :
    |q+z*(2*x+z*e)-(p+z*(2*y+z*f))| ≤ (a+1)/10^45 := by
  rw [show q+z*(2*x+z*e)-(p+z*(2*y+z*f)) = (q-p) + z*(2*(x-y)+z*(e-f)) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul]
  have hu := (abs_add_le (2*(x-y)) (z*(e-f))).trans (add_le_add
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left hx (abs_nonneg _)))
    ((abs_mul _ _).le.trans (mul_le_mul hw he (abs_nonneg _) (by norm_num))))
  rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hu
  apply (add_le_add hq (mul_le_mul hw hu (abs_nonneg _) (by norm_num))).trans
  linarith

theorem accumulated_fee {w : ℕ → ℤ} {k n : ℕ} (hk : k ≤ 72) (hn : n ≤ 861)
    (hw : ∀ i < n,|realMass w i| ≤ 2) :
    |carry w k n - meter (realMass w) k n| ≤ (n:ℝ)/10^49 ∧
    |actualFee w k n - bill (realMass w) n (block k)| ≤ (n:ℝ)/10^45 := by
  induction n with
  | zero =>
    simp [meter,carry,bill,drip,actualFee,paint]
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega) (fun i hi => hw i (by omega))
    rw [meter_step,fee_add,bill_step,Nat.cast_succ]
    exact ⟨carry_round (position k).property (hw n n.lt_succ_self) h₁
      (key_close hk n) (carry_add w k n),
      fee_round (by exact_mod_cast (show n ≤ 861 by omega))
        (hw n n.lt_succ_self) h₁ (key_close hk n) h₂⟩

#print axioms accumulated_fee
end Response.SATModel.Field.Mesh
