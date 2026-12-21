module

public import SATReverseEdgeTrial
public import SATEnergyFixedWindowNormalize
@[expose] public section

/-! XXVI (8): the compatible star experiments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER Reveal
variable {d : ℕ} {K : Arms d} {ν κ : SAT.ChannelLaw}

open WindowTrace.FixedBank.Palm
variable {m n : ℕ}


def cMask (i : Fin 3 → Bool) : ℝ := if ∀ k,i k = true then 0 else 1
def vMask (m n : ℕ) (i : Fin (n+m) → Bool) : ℝ :=
  if (∀ k : Fin n,i (Fin.castAdd m k)=false) ∨ (∀ k : Fin m,i (Fin.natAdd n k)=false) then 1 else 0

abbrev cWorld := Fin 3 → WholeHalf × Bool
def vLine (x : rawPair m n) : Fin (n+m)→WholeClauseHalf := Fin.addCases x.2 x.1

def starMass (M : (Fin n→Bool)→ℝ) (x : Fin n→UnitInterval) (i : Fin n→Bool) :=
  M i * Trial.weights x i / Trial.partition id M x

def cMass (x : cWorld) := starMass cMask (Vprior ∘ x)
def vMass (x : rawPair m n) := starMass (vMask m n) (Cprior ∘ vLine x)

structure cGood (A : VPost K ν) (x : cWorld) : Prop where
  cells : ∀ i, Cell (Vprior (x i)) (K.v (x i)) (A.post (x i))
  pos : 0 < Trial.partition id cMask (Vprior ∘ x)

structure vGood (B : CPost K κ) (x : rawPair m n) : Prop where
  cells : ∀ i, Cell (Cprior (vLine x i)) (K.c (vLine x i)) (B.post (vLine x i))
  pos : 0 < Trial.partition id (vMask m n) (Cprior ∘ vLine x)

def cTrial (A : VPost K ν) (x : cWorld) (h : cGood A x) : Trial 3 (Q d) :=
  ⟨Vprior ∘ x,K.v ∘ x,A.post ∘ x,h.cells⟩
def vTrial (B : CPost K κ) (x : rawPair m n) (h : vGood B x) : Trial (n+m) (Q d) :=
  ⟨Cprior ∘ vLine x,K.c ∘ vLine x,B.post ∘ vLine x,h.cells⟩

theorem starMass_total {M : (Fin n→Bool)→ℝ} {x : Fin n→UnitInterval}
    (hp : 0 < Trial.partition id M x) : ∑ i,starMass M x i = 1 := by
  unfold starMass
  rw [←Finset.sum_div]
  exact div_self hp.ne'

theorem starMass_nn {M : (Fin n→Bool)→ℝ} {x : Fin n→UnitInterval}
    (hp : 0 < Trial.partition id M x) (i : Fin n → Bool) (hi : 0 ≤ M i) :
    0 ≤ starMass M x i := div_nonneg (mul_nonneg hi (Finset.prod_nonneg fun _ _=>wt_nn _ _)) hp.le

theorem cGood.one {A : VPost K ν} {x : cWorld} (h : cGood A x) :
    ∑ i,cMass x i = 1 := starMass_total h.pos

theorem cGood.nn {A : VPost K ν} {x : cWorld} (h : cGood A x) (i : Fin 3 → Bool) :
    0 ≤ cMass x i := starMass_nn h.pos i (by unfold cMask;split <;> norm_num)

theorem vGood.one {B : CPost K κ} {x : rawPair m n} (h : vGood B x) :
    ∑ i,vMass x i = 1 := starMass_total h.pos

theorem vGood.nn {B : CPost K κ} {x : rawPair m n} (h : vGood B x) (i : Fin (n+m) → Bool) :
    0 ≤ vMass x i := starMass_nn h.pos i (by unfold vMask;split <;> norm_num)

#print axioms cGood.nn
#print axioms vGood.one
end Response.SATModel.ReverseReport.Cavity
