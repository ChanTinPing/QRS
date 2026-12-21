module

public import Response.SATModel.Coffers
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology

def bundle (n : ℕ) := (pack pilot).read (fun p => p.1 * digit cash (history n) (p.1-1))

theorem next_charge (n : ℕ) (hn : n ≠ 0) :
    (inside n:ℝ)*(10^33*n) ≤ 6400176440991225*(bundle n:ℝ) := by
  have h : inside n*(10^33*n) ≤ 6400176440991225*bundle n := by
    rw [inside,ite_eq_right hn,addCash]
    exact (Nat.mul_le_mul_right _ (Nat.mod_le _ _)).trans (Nat.div_mul_le_self _ _)
  exact_mod_cast h

theorem next_budget {n : ℕ} {P : Law} (hp : ∀ j < n, pay j ≤ point P j) :
    (bundle n:ℝ) ≤ ((pack pilot).total (fun i => fetch (point P) i.1 n * i.1))*cash := by
  rw [bundle,Batch.agree,←Batch.scale]
  apply Batch.mono
  intro i
  rw [digit_history,Nat.cast_mul]
  by_cases h : i.1 = 0
  · rw [h,Nat.cast_zero,zero_mul,mul_zero,zero_mul]
  by_cases ht : i.1 ≤ n
  · rw [ite_eq_left (by omega),show n-1-(i.1-1)=n-i.1 by omega,fetch,ite_eq_left ht,
      mul_comm (point _ _),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact (div_le_iff₀ cash_real).mp (hp _ (by omega))
  · rw [ite_eq_right (by omega),Nat.cast_zero,mul_zero,fetch,ite_eq_right ht,zero_mul,zero_mul]

theorem tick_induction {P : Law} {n : ℕ} (hn : n ≠ 0)
    (h : point P n * n = central * marked pilot (point P) n)
    (hp : ∀ j < n, pay j ≤ point P j) : pay n ≤ point P n := by
  have hc := next_charge n hn
  have hd := next_budget hp
  unfold marked roll at h
  rw [pilot_mass] at h
  unfold central lo hi lower upper at h
  rw [pay,div_le_iff₀ cash_real]
  apply (mul_le_mul_iff_left₀ (show (0:ℝ)<n by exact_mod_cast Nat.pos_of_ne_zero hn)).mp
  unfold cash at *
  push_cast at *
  linarith only [hc,hd,h]

theorem pay_le (n : ℕ) : pay n ≤ point (arm central trial) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n=0
    · rw [hn]; exact opening_fee
    exact tick_induction hn (lattice_palm pilot_pos (pad_pos (rates_band central_rates)).le n) ih

#print axioms pay_le
end Response.SATModel.Field.Mesh
