module

public import Response.Regular.HardPriceSmall
public import Response.Regular.SoftPriceSmall
public import Response.Regular.UniformRegularRows
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

theorem scale_price {C : Type*} {k d M N V W A : ℝ}
    (a : Labels C) (s : RegularScales k d M N)
    (v : 0 ≤ V) (w : 0 ≤ W) (ha : 1 ≤ A) :
    let z := reciprocalRoot k
    let ρ := slotRate k
    let b := (1-1/1000000)/k
    256*k^(pairDegree a) * (if hardPair a then hardPrice k d V W M ρ b (√k) N 127 64
      else regularPrice k d V W M ρ b (√k) N 127 64 (pairDegree a)) ≤
      remainderScale A k*((softRow a+z^2)*V^2 + z^2*V*W + z^4*W^2) := by
  intro z ρ b
  have k1 : 0 ≤ k := by linarith [s.large]
  have e : z^2 = 1/k := by unfold z reciprocalRoot; rw [div_pow,sq_sqrt k1,one_pow]
  rw [show z^4 = (z^2)^2 by ring,e,softRow]
  split
  next h =>
    have g : pairDegree a = 0 := by
      rcases a with ⟨i,j⟩
      cases i <;> cases j <;> simp [hardPair,pairDegree,missingDegree] at h ⊢
    rw [g,zero_add]
    exact hard_price_small s v w ha
  next =>
    apply soft_price_small s v w ha
    rcases a with ⟨i,j⟩
    cases i <;> cases j <;> norm_num [pairDegree,missingDegree]

end Response.Regular
