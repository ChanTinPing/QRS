module

public import Response.Regular.SourceWeight
public import Response.Regular.PinRemainder
public import Response.Regular.Coupling
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ} {p : ℝ}

def letterBase (p : ℝ) (a b : Labels C) :=
  tensor (q p (Fintype.card C)) p a b * pairPort p b

def pairScale (p : ℝ) (d : ℕ) (a : Labels C) :=
  sourceScale p d a.1 * sourceScale p d a.2

def unzipLetters (C : Type*) (d : ℕ) : (Fin d → Labels C) ≃ StarPair C d where
  toFun x := (Prod.fst ∘ x,Prod.snd ∘ x)
  invFun x i := (x.1 i,x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

theorem pair_weight (hp : 1-p ≠ 0) (hq : q p (Fintype.card C) ≠ 0)
    (a : Labels C) (x : Fin d → Labels C) :
    let y := unzipLetters C d x
    (if (signal y.1,signal y.2) = a then productStars p y else 0) =
      pairScale p d a * ((starRule (Fin d) a.1).event y.1 * (starRule (Fin d) a.2).event y.2 *
      ∏ i, letterBase p a (x i)) := by
  intro y
  have e : (if (signal y.1,signal y.2) = a then productStars p y else 0) =
      (if signal y.1 = a.1 then starLaw p y.1 else 0) *
      (if signal y.2 = a.2 then starLaw p y.2 else 0) := by
    cases a
    simp only [Prod.mk.injEq,productStars]
    split_ifs <;> first | ring1 | tauto
  rw [e,source_weight hp hq,source_weight hp hq]
  have w (i) : letterBase p a (x i) =
      (kernel (q p (Fintype.card C)) p a.1 (y.1 i) * portMass p (y.1 i)) *
      (kernel (q p (Fintype.card C)) p a.2 (y.2 i) * portMass p (y.2 i)) := by
    simp [letterBase,pairPort,tensor,y,unzipLetters]
    ring
  simp_rw [w]
  simp only [Finset.prod_mul_distrib]
  unfold pairScale
  ring

end Response.Regular
