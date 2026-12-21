module

public import SATReversePanelGather
@[expose] public section

noncomputable section
open scoped Classical
open MeasureTheory Response.SATModel.EnergyBridge Response.SATModel.CensusReturn
namespace Response.SATModel.ReverseReport

variable {d m n : ℕ} {v : List RouteDigit}

theorem fake_arm0 (s : Bool) (x x' : Fin m → ClausePanel d) (y : Fin n → ClausePanel d) :
    rawRead (bareChildShape 0) (originalSignArm (fakeStar (flatPanel x y)) s)=
    rawRead (bareChildShape 0) (originalSignArm (fakeStar (flatPanel x' y)) s) := by
  cases s
  · rfl
  · refine congrArg (Sigma.mk (β:=fun n=>Fin n→ShapesAt 0) m) ?_
    funext i
    rfl

theorem fake_hits (x x' : Fin m → ClausePanel d) (y : Fin n → ClausePanel d)
    (h : ∀ j,(x j).2=(x' j).2) :
    rootHitsAgree (fakeWorld (flatPanel x y)) (fakeWorld (flatPanel x' y)) := by
  intro s j hj
  cases s
  · change j<n at hj
    exact (fakePath_read (flatPanel x y) false ⟨j,hj⟩).trans
      (fakePath_read (flatPanel x' y) false ⟨j,hj⟩).symm
  · change j<m at hj
    exact (fakePath_read (flatPanel x y) true ⟨j,hj⟩).trans ((h ⟨j,hj⟩).trans
      (fakePath_read (flatPanel x' y) true ⟨j,hj⟩).symm)

theorem fake_bits (x x' : Fin m → ClausePanel d) (y : Fin n → ClausePanel d)
    (h : ∀ j,(x j).2=(x' j).2) (s : Bool) (j : ℕ)
    (hj : j < (if s then m else n)) :
    variablePortBits s j (fakeWorld (flatPanel x y)) =
    variablePortBits s j (fakeWorld (flatPanel x' y)) := by
  apply variablePortBits_agree (d:=0) _ (fake_hits x x' y h)
  · cases s <;> exact hj
  · intro k hk t
    have : k=0 := by omega
    subst k
    exact fake_arm0 t x x' y

def armResult (s : Bool) (x : Fin m → ClausePanel d) (y : Fin n → ClausePanel d) (j : ℕ) :=
  (variablePortSymbol d s j (fakeWorld (flatPanel x y))).2

structure ArmShift (x x' : Fin m → ClausePanel d) (i : Fin m) (v : List RouteDigit) : Prop where
  hits : ∀ j,(x j).2=(x' j).2
  mask : ∀ k : Fin (d+1),PairCensored k.val v ((x i).1 k) ((x' i).1 k)
  rest : ∀ j, j≠i → x j=x' j

#print axioms fake_bits
end Response.SATModel.ReverseReport
