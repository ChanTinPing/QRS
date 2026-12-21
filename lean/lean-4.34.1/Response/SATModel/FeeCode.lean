module

public import Response.SATModel.Drip
public import Response.SATModel.Tariff
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh

def sumZ (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => sumZ f n + f n

def integerCoeff : ℕ → ℤ
  | 0 => sumZ (fun k => weight72 k * 31^(72-(k+1))) 72
  | k+1 => -weight72 k * 31^72

def tariffUnit := basis72 * 31^72

def paidColumn (b : Bool) (k : ℕ) : ℤ :=
  integerCoeff k * (drip (balance b) k 861).2

def paidTotal (b : Bool) := sumZ (paidColumn b) 73

def quoteUnit := tariffUnit * cash^3

set_option maxRecDepth 18000
set_option maxHeartbeats 17000000

theorem tariff_abs : running (fun j => (integerCoeff j).natAbs) 73 ≤ 20*tariffUnit :=
  by decide +kernel

#print axioms tariff_abs
end Response.SATModel.Field.Mesh
