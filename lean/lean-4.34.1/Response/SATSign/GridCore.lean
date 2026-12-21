module

public import Lean
@[expose] public section

namespace Response.SATSign

structure Box where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

/-- Ceiling division, for a positive denominator, including negative numerators. -/
def ceilDiv (a b : Int) : Int := -((-a) / b)

theorem floor_mul_le (a : Int) {b : Int} (hb : 0 < b) : (a / b) * b ≤ a :=
  Int.ediv_mul_le a (by omega)

theorem le_ceil_mul (a : Int) {b : Int} (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  have h := floor_mul_le (-a) hb
  simp only [ceilDiv, Int.neg_mul]
  omega

theorem lt_floor_succ_mul (a : Int) {b : Int} (hb : 0 < b) :
    a < (a / b + 1) * b :=
  Int.lt_ediv_add_one_mul_self a hb

theorem lt_ceil_mul_add (a : Int) {b : Int} (hb : 0 < b) :
    ceilDiv a b * b < a + b := by
  have h := lt_floor_succ_mul (-a) hb
  rw [Int.add_mul, Int.one_mul] at h
  simp only [ceilDiv, Int.neg_mul]
  omega

def Box.add (I J : Box) : Box := ⟨I.lo + J.lo, I.hi + J.hi⟩

def Box.neg (I : Box) : Box := ⟨-I.hi, -I.lo⟩

/-- Product by a known signed scalar, on the old denominator grid. -/
def Box.scale (a : Int) (I : Box) : Box :=
  if 0 ≤ a then ⟨a * I.lo, a * I.hi⟩ else ⟨a * I.hi, a * I.lo⟩

/-- Rescaling from denominator d to denominator e. -/
def Box.rescale (I : Box) (d e : Int) : Box :=
  ⟨I.lo * e / d, ceilDiv (I.hi * e) d⟩

/-- Signed product before reducing the resulting denominator d*e. -/
def Box.mul (I J : Box) : Box :=
  ⟨min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)),
    max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))⟩


end Response.SATSign
