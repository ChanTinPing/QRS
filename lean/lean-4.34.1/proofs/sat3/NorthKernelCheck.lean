module

public import NorthKernelBase
@[expose] public section
open Response.SATSign.Middle.NorthFinite
open Response.SATSign.Middle.NorthFinite.Pack
open Response.SATSign.Middle.NorthFinite.Pack.Batch
namespace NorthCert.Kernel
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
set_option exponentiation.threshold 2400

abbrev PairTab := ℕ → ℕ → ℕ × ℕ
abbrev MomTab := ℕ → ℕ → ℕ

def quickWord (s t U V Z a b : ℕ) (q : ℤ) : Bool :=
  decide ((640018*132289363:ℤ) * ((((U*V*Z) >>> (640*(s+t))) % 2^640:ℕ):ℤ) ≤
    640018*132289363*((a*b*2^369:ℕ):ℤ) +
     q * ((100*(s+2)*(s+1)*2^368:ℕ):ℤ))

def cell (s t : ℕ) (u v : ℕ × ℕ) (p : ℕ) (q : ℤ) : Bool :=
  decide (u.2*v.2 ≤ 2^248) && quickWord s t u.1 v.1 p u.2 v.2 q

def lower (L R : PairTab) (Z : MomTab) (i z : ℕ) : Bool :=
  let s := i/26
  let t := i%26
  below (fun r =>
    below (fun l => cell s t (L s r) (R t l) (Z (s+t) (r+l)) (target z r l))
      (if r=s then t else 26)) (s+1)

theorem point_of_lower {L R : PairTab} {Z : MomTab} {i z : ℕ}
    (h : lower L R Z i z) (j : ℕ) (hj : j < i) :
    cell (i/26) (i%26) (L (i/26) (j/26)) (R (i%26) (j%26))
      (Z (i/26+i%26) (j/26+j%26)) (signedRow z j) := by
  unfold lower at h
  dsimp only at h
  have hh := below_iff.mp h (j/26) (by omega)
  have h₁ := below_iff.mp hh (j%26) (by split <;> omega)
  rw [target_eq z (j/26) (j%26) (by omega), Nat.div_add_mod] at h₁
  exact h₁

#print axioms point_of_lower
end NorthCert.Kernel
