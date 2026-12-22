module

public import NorthBlock2
public import NorthRow79Fixture
@[expose] public section

/-! Compare all entries of the original matrix's zero-based row 79
with the signed words stored in the compact North certificate.
The fixture comes from the separately archived matrix. -/
open Response.SATSign.Middle.NorthFinite Response.SATSign.Middle.NorthFinite.Pack
open Response.SATSign.Middle.NorthFinite.Pack.Batch
open NorthCert.Block2
namespace NorthRaw
set_option maxHeartbeats 0
set_option maxRecDepth 80000
def oldCode (z : ℤ) : ℕ := (z % 2^64).toNat

theorem col_eq {xs : List ℤ} (h : xs.all (fun z=>decide (-(2^63)≤z ∧ z<2^63))) (i : ℕ)
    (hi : i<xs.length) :
    signedRow (encodeList (2^64) (xs.map oldCode)) i = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    have hc : oldCode x < 2^64 := by
      unfold oldCode
      have a := Int.emod_lt_of_pos x (show (0:ℤ)<2^64 by decide)
      omega
    have he : encodeList (2^64) ((x::xs).map oldCode) =
        oldCode x+2^64*encodeList (2^64) (xs.map oldCode) := by
      simp [encodeList]
    rw [he]
    cases i with
    | zero =>
      simp only [signedRow,pick,digit,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hc,List.getElem_cons_zero]
      unfold signedVal oldCode
      split <;> omega
    | succ i =>
      have hj : i<xs.length := Nat.lt_of_succ_lt_succ hi
      unfold signedRow pick digit
      rw [pow_succ' (2^64) i,←Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (show (0:ℕ)<2^64 by decide),Nat.div_eq_of_lt hc,
        zero_add,List.getElem_cons_succ]
      exact ih h.2 i hj

private theorem oldChecks :
    RowFixture.row.length = 2496 ∧
    RowFixture.row.all (fun z=>decide (-(2^63)≤z ∧ z<2^63))=true ∧
    encodeList (2^64) (RowFixture.row.map oldCode) = z79 := by decide +kernel

theorem old_row79 (i : Fin 2496) :
    signedRow z79 i.val = RowFixture.row[i.val]'(by rw [oldChecks.1];exact i.isLt) := by
  refine (congrArg (fun z=>signedRow z i.val) oldChecks.2.2.symm).trans ?_
  exact col_eq oldChecks.2.1 i.val (by rw [oldChecks.1];exact i.isLt)

#print axioms old_row79
end NorthRaw
