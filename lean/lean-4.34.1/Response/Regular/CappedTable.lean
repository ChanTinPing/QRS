module

public import Response.Regular.UniformJointCaps
public import Response.Regular.PairBudget
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

variable {C : Type*} [Fintype C]

def cappedTable (H J : Labels C → Labels C → ℝ) (t : ℝ) (a b : Labels C) :=
  let P := softCut (Fintype.card C)
  cappedGauge t (H a b) (productTable J (out H) a b) (out H a*P) (out H b*P)
    (hardPair a) (hardPair b)

def tiny (k : ℕ) := 1/((k:ℝ)-1)^40

def tinyRow (H : Labels C → Labels C → ℝ) (a : Labels C) :=
  decide (out H a < tiny (Fintype.card C))

theorem tiny_le {k : ℕ} (hk : 5 ≤ (k:ℝ)) : tiny k ≤ rareCut k := by
  have u : 0 < (k:ℝ) := by linarith
  unfold tiny rareCut
  rw [show 40 = 2*20 from rfl,pow_mul]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ u.le (by nlinarith) 20)

theorem capped_budget {t : ℝ} (ht : 0 < t) (hb : t ≤ 1/2)
    {H J : Labels C → Labels C → ℝ}
    (hs : ∀ a b, H a b = H b a) (js : ∀ a b, J a b = J b a)
    (c : ∀ a b, CapReady (H a b) (productTable J (out H) a b)
      (out H a*softCut (Fintype.card C)) (out H b*softCut (Fintype.card C))) :
    PairBudget H (productTable J (out H)) (cappedTable H J t) t := by
  have sy (a b) : productTable J (out H) a b = productTable J (out H) b a := by
    unfold productTable; rw [js a b,mul_comm (out H a)]
  have v (a b) := cappedGauge_bounds ht.le hb (c a b) (hardPair a) (hardPair b)
  refine ⟨fun a b => (v a b).1,?_,?_⟩
  · intro a b
    unfold cappedTable
    rw [hs b a,sy b a]
    exact (v a b).2.1
  · intro a b
    unfold cappedTable
    rw [hs b a,sy b a]
    exact (v a b).2.2

end Response.Regular
