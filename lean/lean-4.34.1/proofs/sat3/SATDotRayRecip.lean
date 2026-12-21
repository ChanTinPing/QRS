module

public import SATDotRayArms
public import Response.SATModel.Certified
@[expose] public section
open Response.SATSign.Middle.NorthFinite
namespace Response.SATModel.Field.Mesh.Ray
abbrev Entry := ℕ × ℕ × ℤ
def from84 (p : ℕ × ℕ) : Entry := (31^p.1,32^p.1,p.2*10000)
def from62 (p : ℕ × ℕ) : Entry := (p.1,10^22,-(p.2:ℤ))
def mixture := small.map from84 ++ Arms.rows.map from62
def G (a b : Entry) : ℕ := a.2.1*b.2.1 - (a.2.1-a.1)*(b.2.1-b.1)
def C (a b : Entry) : ℤ := 10^42*a.2.2*b.2.2*(a.2.1:ℤ)*b.2.1
def off : ℕ := 10^128
def charge (x y : ℤ) (p q g : ℕ) : ℕ :=
  let z := 10^42 * x.natAbs * y.natAbs * p * q / g
  if x < 0 ↔ y < 0 then off + z + 1 else off - z
def pay (a b : Entry) := charge a.2.2 b.2.2 a.2.1 b.2.1 (G a b)
def innerPay (a : Entry) : List Entry → ℕ
  | [] => 0
  | b::bs => pay a b + innerPay a bs
def bothPay (s : List Entry) : List Entry → ℕ
  | [] => 0
  | a::as' => innerPay a s + bothPay s as'
def unitBill (a b : Entry) : ℤ := (pay a b:ℤ) - off
def innerBill (a : Entry) (l : List Entry) : ℤ := (innerPay a l:ℤ) - (l.length:ℤ)*off
def bothBill (s r : List Entry) : ℤ := (bothPay s r:ℤ) - (r.length:ℤ)*s.length*off

set_option maxHeartbeats 0
set_option maxRecDepth 12000
theorem repay : bothBill mixture mixture ≤ 57^2 * 10^68 := by decide +kernel
theorem inRange : mixture.all (fun x => decide (0 < x.1 ∧ x.1 ≤ x.2.1)) := by decide +kernel
#print axioms repay
end Response.SATModel.Field.Mesh.Ray
