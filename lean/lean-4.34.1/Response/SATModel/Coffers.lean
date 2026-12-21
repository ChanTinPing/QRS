module

public import Response.SATModel.LatticePalm
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology

def cash : ℕ := 10^54
def opening : ℕ := 999999999999999999999999999927176727754018497734970975
def origin := Pack.step cash opening 96 % cash
def addCash (q j : ℕ) := (6400176440991225 *
  (pack pilot).read (fun p => p.1 * digit cash q (p.1-1)) / (10^33*j)) % cash

def history : ℕ → ℕ
  | 0 => 0
  | n+1 => let prev := history n
           (if n = 0 then origin else addCash prev n) + cash*prev


def inside (n : ℕ) := if n = 0 then origin else addCash (history n) n
def pay (n : ℕ) : ℝ := (inside n:ℝ)/cash

theorem cash_pos : 0 < cash := by unfold cash;positivity
theorem cash_real : (0:ℝ) < cash := by exact_mod_cast cash_pos

set_option maxRecDepth 4096 in
theorem opening_fee : pay 0 ≤ point (arm central trial) 0 := by
  have h0 : zeroCount pilot = 98516407864598636 := by decide +kernel
  have hd := pad_pos (rates_band central_rates)
  let x := central * ((zeroCount pilot:ℝ)/purse pilot - 1)
  have h : Below (1+x/2^96) ((opening:ℝ)/cash) (1/(cash:ℝ)) := by
    unfold x
    rw [h0,pilot_mass]
    constructor <;> norm_num [opening,cash,central,lo,hi,lower,upper]
  have heu := (h.step cash_pos 96).under
  rw [trial,lattice_zero pilot_pos hd.le,pay,inside,ite_eq_left rfl,origin]
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.mod_le _ _)) cash_real.le)
    (heu.trans ?_)
  have hg : (1+x/2^96) ≤ exp (x/2^96) := by
    rw [add_comm];exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ (h.low.trans h.under) hg (2^96)).trans_eq ?_
  rw [←Real.exp_natCast_mul]
  push_cast
  change exp (_ * (x/2^96)) = exp x
  congr 1; ring

theorem history_rec (n : ℕ) : history (n+1) = inside n + cash * history n := rfl

theorem inside_small (n : ℕ) : inside n < cash := by
  unfold inside
  split <;> exact Nat.mod_lt _ cash_pos

theorem digit_succ (n k : ℕ) :
    digit cash (history (n+1)) (k+1) = digit cash (history n) k := by
  rw [history_rec,digit,digit,pow_succ',←Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ cash_pos,Nat.div_eq_of_lt (inside_small _),zero_add]

theorem digit_zero (n : ℕ) : digit cash (history (n+1)) 0 = inside n := by
  rw [history_rec,digit,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (inside_small n)]

theorem digit_history (k n : ℕ) :
    digit cash (history n) k = if k<n then inside (n-1-k) else 0 := by
  induction n generalizing k with
  | zero => simp [history,digit]
  | succ n ih =>
    cases k with
    | zero => rw [digit_zero,ite_eq_left (by omega),Nat.add_sub_cancel,Nat.sub_zero]
    | succ k =>
      rw [digit_succ,ih]
      split_ifs <;> first | rfl | omega | exact congrArg inside (by omega)

#print axioms opening_fee
#print axioms digit_history
end Response.SATModel.Field.Mesh
