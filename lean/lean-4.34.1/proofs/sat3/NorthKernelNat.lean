module

public import NorthKernelCheck
@[expose] public section
open Response.SATSign.Middle.NorthFinite.Pack.Batch
namespace NorthCert.Kernel
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
set_option exponentiation.threshold 1200

/-- Read an unsigned IQ lane. Its sign is moved to the left-hand side so
that both the extraction and the comparison are entirely in Nat. -/
def adj (q : Nat) := bif Nat.ble (2^63) q then 2^64 else (0:Nat)
def fastCell (s t : Nat) (u v : Nat × Nat) (p q : Nat) : Bool :=
  let mass := u.2*v.2
  let x := (((u.1*v.1*p) >>> (640*(s+t))) % 2^640)
  let scale := 100*(s+2)*(s+1)*2^368
  let H := 640018*132289363
  Nat.ble mass (2^248) && Nat.ble (H*x + adj q*scale) (H*mass*2^369 + q*scale)

def fastLower (L R : PairTab) (Z : MomTab) (i z : Nat) : Bool :=
  let s := i/26
  let t := i%26
  below (fun r =>
    below (fun l => fastCell s t (L s r) (R t l) (Z (s+t) (r+l))
        ((chunk z r >>> (64*l)) % 2^64))
      (if r=s then t else 26)) (s+1)

theorem signedVal_eq (q : Nat) : signedVal q = (q:ℤ) - adj q := by
  by_cases h : q < 2^63
  · have hh : Nat.ble (2^63) q = false := Bool.eq_false_iff.mpr (fun he => not_le.mpr h (Nat.le_of_ble_eq_true he))
    simp only [signedVal,ite_eq_left h,adj,hh,Bool.cond_false,Nat.cast_zero,sub_zero]
  · have hh : Nat.ble (2^63) q = true := Nat.ble_eq_true_of_le (not_lt.mp h)
    simp only [signedVal,ite_eq_right h,adj,hh,Bool.cond_true]

theorem fastCell_eq (s t : Nat) (u v : Nat × Nat) (p q : Nat) :
    fastCell s t u v p q = cell s t u v p (signedVal q) := by
  apply Bool.eq_iff_iff.mpr
  simp only [fastCell,cell,quickWord,Bool.and_eq_true,Nat.ble_eq,decide_eq_true_eq,signedVal_eq]
  refine and_congr_right (fun _ => ?_)
  rw [← Nat.cast_le (α := ℤ),sub_mul,← add_sub_assoc,le_sub_iff_add_le]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]

theorem fastLower_eq (L R : PairTab) (Z : MomTab) : fastLower L R Z = lower L R Z := by
  funext i z
  simp only [fastLower,fastCell_eq,lower,target]
#print axioms fastLower_eq
end NorthCert.Kernel
