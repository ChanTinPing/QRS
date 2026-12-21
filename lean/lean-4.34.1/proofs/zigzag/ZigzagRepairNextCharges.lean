module

public import ZigzagRepairNextLogs
@[expose] public section

/-! Pointwise scores for the class costs and a lower bound on the
symmetry divisor of an arbitrary leftover. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness

variable {P Q T : Finset (Block n)} {g m : ℕ} {x : ℝ}

def score (x : ℝ) (i : ℕ) := log x + log (classCost i) - i*(log x-1)
def bill (x : ℝ) (P : Finset (Block n)) := ∑ A ∈ P, score x A.card

theorem bill_eq (x : ℝ) (P : Finset (Block n)) :
    bill x P = P.card * log x + log (blockFactor P) - points P * (log x-1) := by
  unfold bill score blockFactor points
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_sum,sum_mul,
    log_prod (fun A _ => ?_)]
  unfold classCost
  exact (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (by positivity)).ne'

theorem classes_total (cap : ∀ A ∈ P, A.card ≤ b) :
    (∑ i : Fin (b+1), (classes P i).card) = P.card := by
  let f (A : Block n) := A.card
  have h := sum_fiberwise_of_maps_to (s:=P) (t:=range (b+1)) (g:=f)
    (fun a ha => mem_range.mpr (Nat.lt_succ_of_le (cap a ha))) (fun _ => 1: Block n → ℕ)
  rw [Fin.sum_univ_eq_sum_range (f:=fun i => (classes P i).card)]
  simpa only [sum_const,Nat.nsmul_eq_mul,mul_one,classes,f] using h

theorem sizeFactor_lower (cap : ∀ A ∈ P, A.card ≤ b) (hx : 0 < x) :
    P.card * log x - (b+1:ℝ)*x ≤ log (sizeFactor b P) := by
  have h := sum_le_sum (s:=(univ : Finset (Fin (b+1)))) (fun i _ =>
    Lfac_at (classes P i).card hx)
  rw [sum_sub_distrib,←sum_mul,←Nat.cast_sum,classes_total cap,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one] at h
  unfold sizeFactor
  rw [log_prod (fun _ _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  exact h

theorem log_expected (b : ℕ) (P : Finset (Block n)) :
    log (expectedPartitions b P) =
    Lfac (points P) - log (blockFactor P) - log (sizeFactor b P) := by
  rw [expectedPartitions,log_div (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (mul_pos (blockFactor_pos _) (sizeFactor_pos _ _)).ne',
    log_mul (blockFactor_pos _).ne' (sizeFactor_pos _ _).ne',← sub_sub,Lfac]

theorem expected_upper (cap : ∀ A ∈ P, A.card ≤ b) (hx : 0 < x) (hy : 0 < points P)
    {a : ℝ} (ha : 0 < a) :
    log (expectedPartitions b P) + bill x P ≤
      (points P:ℝ)*log (points P/x) + P.card * (log x - log a) +
        (b+1:ℝ)*a + (log (points P) + 1) := by
  rw [log_expected,bill_eq,log_div (by positivity) hx.ne']
  have u := Lfac_upper (points P)
  unfold mainTerm at u
  linarith only [u,sizeFactor_lower cap ha]

theorem expected_difference (h : T ⊆ P) (hx : (points P:ℝ) = x) (xp : 0 < x)
    (hy : 0 < points (P \ T)) (b : ℕ) (cap : ∀ A ∈ T, A.card ≤ b)
    (hp : P.card ≤ points P) :
    log (expectedPartitions b (P \ T)) - log (expectedPartitions b P) ≤
      (points (P \ T):ℝ)*log (points (P \ T)/x) + bill x T + log x + 1 := by
  have e : (matchingWays b P T:ℝ) ≤ x^T.card := by
    unfold matchingWays
    rw [Nat.cast_prod]
    have bound (i : Fin (b+1)) :
        ((classes P i).card.descFactorial (classes T i).card:ℝ) ≤ x^(classes T i).card := by
      refine (Nat.cast_le.mpr (Nat.descFactorial_le_pow _ _)).trans ?_
      rw [Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) ((Nat.cast_le.mpr
        ((card_le_card (filter_subset _ _)).trans hp)).trans_eq hx) _
    simpa only [prod_pow_eq_pow_sum,classes_total cap] using Finset.prod_le_prod₀
      (s:=univ) (fun i _ => by positivity) (fun i _ => bound i)
  have s := size_split (b:=b) h (Q:=P) (fun _ => rfl)
  have p : 0 < (matchingWays b P T:ℝ) := pos_of_mul_pos_right
    ((sizeFactor_pos b P).trans_eq s.symm) (sizeFactor_pos _ _).le
  have l := log_le_log p e
  rw [log_pow] at l
  have prod : blockFactor (P \ T) * blockFactor T = blockFactor P := prod_sdiff h
  have u := Lfac_upper (points (P \ T))
  have d := Lfac_lower (points P)
  have y : (points (P \ T):ℝ) ≤ points P := Nat.cast_le.mpr (Nat.le.intro (points_split h))
  have ly := log_le_log (by positivity) (y.trans_eq hx)
  have sum : (points (P \ T):ℝ) + points T = x := by rw [←Nat.cast_add,points_split h,hx]
  unfold mainTerm at u d
  rw [hx] at d
  rw [log_expected,log_expected,bill_eq,log_div (by positivity) xp.ne',←prod,←s,
    log_mul (blockFactor_pos _).ne' (blockFactor_pos _).ne',
    log_mul (sizeFactor_pos _ _).ne' p.ne']
  linarith only [u,d,ly,l,congrArg (fun z => z*(log x - 1)) sum]

#print axioms expected_difference
end Witness

end Response.Zigzag.Replica.FibreRepair
