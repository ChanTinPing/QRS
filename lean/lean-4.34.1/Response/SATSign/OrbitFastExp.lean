module

public import Response.SATSign.ExpFull
@[expose] public section

namespace Response.SATSign

/-- One pass over the integer Taylor terms.  Accumulating term and
partial sum together avoids recomputing the earlier divisions. -/
def expAccumulate (d u : ℤ) : Nat → ℤ × ℤ
  | 0 => (d,d)
  | n+1 =>
    let (a,s) := expAccumulate d u n
    let a' := a*u/(d*(n+1:ℕ))
    (a',s+a')

theorem expAccumulate_eq (d u : ℤ) (n : ℕ) :
    expAccumulate d u n = (expTerm d u n,expLo d u n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [expAccumulate,ih,expTerm,expLo]

def expPositiveFast (u : ℤ) : Box :=
  let a := (expAccumulate orbitScale (u/128) 28).2
  (Box.mk a (a+64)).squareRepeat orbitScale 7

def expEnclosureFast (u : ℤ) : Box :=
  if 0≤u then expPositiveFast u else (expPositiveFast (-u)).invGrid orbitScale

theorem expPositiveFast_eq (u : ℤ) : expPositiveFast u = expPositive u := by
  simp [expPositiveFast,expPositive,expAccumulate_eq]

theorem expEnclosureFast_eq (u : ℤ) : expEnclosureFast u = expEnclosure u := by
  simp [expEnclosureFast,expEnclosure,expPositiveFast_eq]

end Response.SATSign
