module

public import Response.SAT.GMiniData
public import Response.SAT.GDiagonalTable
@[expose] public section

namespace Response.SAT.Frame.Diag

abbrev Entry := ℕ × ℕ × ℕ

def baseP : List Entry :=
  [(7300,7300,15618359254),
   (5840,7300,2162940831),
   (3358,7300,5061902362),
   (3212,7300,9048894493),
   (73,7300,108803060)]

def onP : List Entry :=
  [(5840,7300,272783608783227000),
   (7300,5840,292696812224402571),
   (3358,7300,638391940188354000),
   (7300,3358,684994551822103842),
   (3212,7300,1141219426773681000),
   (7300,3212,1224528444928159713),
   (73,7300,13721915518020000),
   (7300,73,14723615350835460),
   (5329,7300,4769461671067446172),
   (7300,5329,4769461671067446172)]

def onN : List Entry :=
  [(7300,7300,5016664481356229758),
   (4600,4600,4117005758474432800)]

def S : ℕ := 10^9

def layer (i j : ℕ) (up : Bool) (k : ℕ) (t : Entry) (x y : ℕ × ℕ) :=
  let u := t.1
  let v := t.2.1
  let a := x.1
  let b := y.1
  let l := 2*i+a
  let r := 2*j+b
  let d := u*31^l*32^r+v*31^r*32^l
  let m := S*(7300*31^(i+j+a+b)*32^(i+j))/d+up.toNat
  let q := S*(u*v*31^(l+r))/(d*7300)+up.toNat
  x.2*y.2*m*q^k

def fastsum (f : ℕ × ℕ → ℕ) :=
  f (3,4449997) +
  f (14,15390047) +
  f (30,24736464) +
  f (49,23222975) +
  f (70,16813940) +
  f (94,9433154) +
  f (120,3969416) +
  f (148,1477363) +
  f (181,417956) +
  f (220,79639) +
  f (272,9049)

def part (i j : ℕ) (up : Bool) (k : ℕ) (t : Entry) : ℕ :=
  t.2.2*(fastsum fun x => fastsum fun y => layer i j up k t x y)

def group (i j : ℕ) (up : Bool) (k : ℕ) (L : List Entry) :=
  (L.map (part i j up k)).sum

def leg (i j h : ℕ) (up : Bool) (L : List Entry) :=
  let z := S*31^(2*h)/32^(2*h)+up.toNat
  group i j up 0 L*S^8 + group i j up 1 L*z*S^6 + group i j up 2 L*z^2*S^4 +
  group i j up 3 L*z^3*S^2 + group i j up 4 L*z^4*(1+up.toNat)

def bill (i j h : ℕ) :=
  let a := 10^10*leg i j h true onP
  let b := 10^10*leg i j h false onN
  let d := 315292500000000000*10^16*S^9
  (a-b+d-1)/d

def check (i j h : ℕ) : Bool :=
  let a := bill i j h
  let k := j+h
  decide (a+single (i+j+2*h) ≤ summed k ∧ a ≤ double k)

def ends (j : ℕ) : Bool :=
  decide (10^10*leg 0 j 0 true baseP ≤ single j*(2500000000*10^16*S^9) ∧
    bill 0 j 0 ≤ boundary j)


def passed (d : ℕ) : Bool :=
  (List.range (min 74 (202-d))).all (check d 0) &&
  (List.range (74-d)).all (check 0 d) && ends d

def run (lo n : ℕ) : Bool := (List.range n).all (fun k => passed (lo+k))

theorem extract {lo n k : ℕ} (h : run lo n = true) (hl : lo ≤ k) (hu : k < lo+n) :
    passed k = true := by
  have h₁ := (List.all_eq_true.mp h) (k-lo) (List.mem_range.mpr (by omega))
  simpa [Nat.add_sub_of_le hl] using h₁

theorem fastsum_eq (f : ℕ × ℕ → ℕ) : fastsum f = (miniTable.map f).sum := by
  simp [fastsum,miniTable,add_assoc]

end Response.SAT.Frame.Diag
