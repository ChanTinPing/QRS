module

public import Response.SAT.GMeasure
@[expose] public section
open MeasureTheory
noncomputable section
namespace Response.SAT.Frame
open ER (Law UnitInterval)
open Reflection
variable {ρ : Law} {A : ChannelLaw} {w : Domain → ℝ} {c : ℝ} {b : Base}

def turn (b : Base) : Base := if b.1 then (true,b.2.swap) else b

theorem flip_kernel (c : ℝ) (w : Domain → ℝ) (i j : Domain) (b : Base)
    (Y Z : UnitInterval) :
    kernel c w i j (b,Z) Y = kernel c w j i (turn b,Y) Z := by
  rcases b with ⟨o,s⟩
  cases o <;> simp only [kernel,raw,post,pre,turn,Green.planes,Green.priors,Green.model,
    Green.Coeff.eval,Green.bend,Green.plane,Prod.fst_swap,Prod.snd_swap,
    Bool.false_eq_true,ite_true,ite_false] <;> ring_nf

theorem den_pos (h : Live b.2) (i j : Domain) (Y Z : UnitInterval) :
    0 < (pre b).eval (1-v i*Y.val) (1-v j*Z.val) := by
  have hg := live_good h j Z
  rw [affine]
  have hi := prior_mem i Y
  nlinarith only [hg.1, mul_nonneg hi.1.le (sub_nonneg.mpr hg.2)]

theorem cont_pair (h : Live b.2) (c : ℝ) (w : Domain → ℝ) (i j : Domain) :
    Continuous (Function.uncurry (fun Z Y => kernel c w i j (b,Z) Y)) := by
  have hn : Continuous (fun z : UnitInterval × UnitInterval =>
      Green.bend (post b).a (post b).b (post b).c (post b).d (u i) (u j) *
        (z.2.val*z.1.val)) := by fun_prop
  have hd : Continuous (fun z : UnitInterval × UnitInterval =>
      (pre b).eval (1-v i*z.2.val) (1-v j*z.1.val)) := by
    unfold Green.Coeff.eval Green.plane
    fun_prop
  have he := hn.div hd (fun z : UnitInterval × UnitInterval => (den_pos h i j z.2 z.1).ne')
  exact continuous_const.mul (he.div_const (w i*w j))

def entry (ρ : Law) (c : ℝ) (w : Domain → ℝ) (i j : Domain) (b : Base) :=
  ∫ Z, (∫ Y, kernel c w i j (b,Z) Y ∂ρ.toMeasure) ∂ρ.toMeasure

theorem pivot (h : Live b.2) (ρ : Law) (c : ℝ) (w : Domain → ℝ) (i j : Domain) :
    entry ρ c w i j b = entry ρ c w j i (turn b) := by
  have he := integral_integral_swap (μ := ρ.toMeasure) (ν := ρ.toMeasure)
    ((cont_pair h c w i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  exact he.trans (by simp only [entry,flip_kernel c w i j b])
end Response.SAT.Frame