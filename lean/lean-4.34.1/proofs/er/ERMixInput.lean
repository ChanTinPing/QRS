module

public import ERGridContraction
@[expose] public section

/-! Single-input probabilities and scaled second moments of a finite experiment. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical

variable {k : ℕ} (G : Chart.Grid k)

def p (z : G.D × G.X) := (1-G.bare z.1)/(k:ℝ)
def P (a : Fin k) (z : G.D × G.X) := (G.post z.2).p a
def r := (k:ℝ) * avg G.joint (p G)
def t (a b : Fin k) := (k:ℝ) * avg G.joint (fun z => P G a z * P G b z)
def cov (a b : Fin k) := (k:ℝ) * avg G.joint (fun z => (P G a z - p G z) * (P G b z - p G z))

theorem cal (j : G.D) (a : Fin k) : avg (G.v j) (fun x => P G a (j,x)) = (1-G.bare j)/(k:ℝ) := by
  exact G.cal j a

end Response.ERLower.Mixed
