module

public import Response.SATModel.CashBridge
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology

def sampleCash (j : ℕ) := (pack small).read (fun s => if s.1=j then 1 else 0)
def balance (deduct : Bool) (j : ℕ) : ℤ :=
  (digit cash (history 861) (860-j):ℤ) -
    if deduct then (sampleCash j:ℤ)*10^36 else 0

def unitFactor (i : ℕ) := cash - cash*31^i / 32^i
def key (k i : ℕ) : ℕ := if k = 0 then i*cash else unitFactor i ^ k / cash^(k-1)

def paint (k : ℕ) (u : ℤ) : ℤ := u*31^k / 32^k
def drip (w : ℕ → ℤ) (k : ℕ) : ℕ → ℤ × ℤ
  | 0 => (0,0)
  | i+1 =>
    let b := drip w k i
    let t := paint k b.1
    let a := w i * key k i
    (t+a,b.2+w i * (2*t+a))

end Response.SATModel.Field.Mesh
