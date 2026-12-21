module

public import SATDotNorthMinusPack
@[expose] public section

/-! Original integer charges for the middle-kernel moment bounds.
The individual finite row certificates live in small independently checked modules. -/
namespace Response.SATSign.Middle.NorthFinite.Arms
set_option exponentiation.threshold 1024

def ceilCharge (a b : ℕ) := a / b + 1
def capNat (i : Idx) := ceilCharge (wt i * R * den i) (scale^2*(den i - vn i))
def skewNat (n : ℕ) (i : Idx) :=
  ceilCharge (wt i * R * (2 * vn i)^n) (scale^2*(den i + vn i)^n)

def total (g : Idx → ℕ) :=
  (List.ofFn fun i : Fin 62 => (List.ofFn fun j : Fin 62 => g (i,j)).sum).sum

def rowTotal (g : Idx → ℕ) (i : Fin 62) : ℕ :=
  (List.ofFn fun j : Fin 62 => g (i,j)).sum

-- BEGIN GENERATED ROW CERTIFICATES

def capBill : Fin 62 → ℕ := ![
    56229715931, 172868890983, 195547676733, 291610304571, 455414586223, 633948852236, 129209356079, 580413256753,
    496819192953, 378103958035, 150404264871, 221754673583, 205447285990, 125236418119, 18292267138, 63720909570,
    24602506828, 31731092420, 16982402677, 6647870024, 7776884090, 4815340801, 3795671087, 2137526946,
    131569329, 1603436459, 884340116, 354618497, 183421922, 133911309, 100471919, 55220195,
    52456606, 17681628, 16697914, 4957463, 6724888, 2645643, 1860211, 461183,
    661774, 126605, 186225, 58574, 61600, 10155, 8005, 10777,
    5216, 1318, 312, 76, 9, 10, 3, 1,
    1, 1, 1, 1, 1, 1]

def skew98Bill : Fin 62 → ℕ := ![
    167465194, 504908206, 557322211, 803059547, 1202674858, 1544573341, 296911698, 1243849693,
    927899844, 598073125, 203663229, 265455902, 187008693, 79035839, 9158046, 24917964,
    6920313, 6286194, 1996086, 571615, 446758, 182583, 86231, 28731,
    1355, 11529, 3066, 643, 208, 104, 45, 17,
    8, 2, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1]

def skew28Bill : Fin 62 → ℕ := ![
    633422744, 1946784062, 2196627135, 3253715355, 5020044506, 6767244707, 1340376727, 5794282333,
    4552636045, 3086043677, 1092522013, 1462492863, 1082983486, 482587712, 57507000, 160680678,
    46045297, 43077060, 14215157, 4155884, 3329274, 1392932, 675675, 230896,
    11021, 95273, 26103, 5606, 1845, 935, 404, 153,
    76, 15, 8, 2, 2, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1]

-- END GENERATED ROW CERTIFICATES

end Response.SATSign.Middle.NorthFinite.Arms
