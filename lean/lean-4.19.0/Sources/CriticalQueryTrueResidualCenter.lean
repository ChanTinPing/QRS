module

public import CriticalQueryTrueResidualGram
public import CriticalQueryCodegreeCentering
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]

def residualRawTwoWalks (G : SimpleGraph V) [DecidableRel G.Adj] (u x : V) : ℝ :=
  (hostHits G u (neighbors G x)).card

theorem residual_codegreeOff_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (u x : V) :
    0≤codegreeOff G u x := by unfold codegreeOff; split <;> positivity

theorem residual_codegreeOff_le_raw (G : SimpleGraph V) [DecidableRel G.Adj] (u x : V) :
    codegreeOff G u x≤residualRawTwoWalks G u x := by
  unfold codegreeOff residualRawTwoWalks
  split <;> first | positivity | rfl

/-- Off-diagonal centered Gram control only needs an upper four-walk
bound. The nonnegative diagonal removal *decreases* the raw product,
so those cross terms do not need to be paid in the upper variance bound. -/
theorem residual_codegreeOff_center_gram (G : SimpleGraph V) [DecidableRel G.Adj]
    (D ε E : ℝ) (hD : 0≤D) (hε : 0≤ε) (hε' : ε≤1)
    (hdeg : ∀ x, |degreeReal G x-D|≤ε*D)
    (hRaw : ∀ x y,x≠y → residualColumnGram (residualRawTwoWalks G) x y≤D^4/(Fintype.card V:ℝ)+E) :
    let n := (Fintype.card V:ℝ)
    let θ := D^2/n
    ∀ x y,x≠y → residualColumnGram (fun u z=>codegreeOff G u z-θ) x y≤
      E+2*θ*(3*ε*D^2+2*D) := by
  classical
  dsimp only
  intro x y hxy
  let n := (Fintype.card V:ℝ)
  let θ := D^2/n
  let c := codegreeOff G
  let b := residualRawTwoWalks G
  let Z := 3*ε*D^2+2*D
  haveI : Nonempty V := ⟨x⟩
  have hn : 0<n := by unfold n; exact_mod_cast Fintype.card_pos
  have hθ : 0≤θ := by unfold θ; positivity
  have hθEq : n*θ=D^2 := by unfold θ; field_simp
  have hθEq' : n*θ^2=D^4/n := by unfold θ; field_simp; ring
  have hx := (abs_le.mp (codegree_col_vs_degree G x D ε hD hε hε' hdeg)).1
  have hy := (abs_le.mp (codegree_col_vs_degree G y D ε hD hε hε' hdeg)).1
  have hRow : n*θ-Z≤∑ u,c u x := by rw [hθEq]; change -Z≤(∑ u,c u x)-D^2 at hx; linarith only [hx] 
  have hRow' : n*θ-Z≤∑ u,c u y := by rw [hθEq]; change -Z≤(∑ u,c u y)-D^2 at hy; linarith only [hy]
  have hG : residualColumnGram c x y≤residualColumnGram b x y := by
    unfold residualColumnGram
    exact sum_le_sum (fun u _ => mul_le_mul (residual_codegreeOff_le_raw G u x)
      (residual_codegreeOff_le_raw G u y) (residual_codegreeOff_nonneg G u y) (by unfold b residualRawTwoWalks; positivity))
  have hU := hG.trans (hRaw x y hxy)
  have he : residualColumnGram (fun u z=>c u z-θ) x y=
      residualColumnGram c x y-θ*(∑ u,c u x)-θ*(∑ u,c u y)+n*θ^2 := by
    unfold residualColumnGram
    simp_rw [show ∀ u,(c u x-θ)*(c u y-θ)=c u x*c u y-θ*c u x-θ*c u y+θ^2 from fun _=>by ring]
    rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,←mul_sum,←mul_sum,sum_const,card_univ,nsmul_eq_mul]
  change residualColumnGram (fun u z=>c u z-θ) x y≤E+2*θ*Z
  rw [he]
  have h1 := mul_le_mul_of_nonneg_left hRow hθ
  have h2 := mul_le_mul_of_nonneg_left hRow' hθ
  change residualColumnGram c x y≤D^4/n+E at hU
  rw [←hθEq'] at hU
  nlinarith only [hU,h1,h2]

end
end JSP960.CriticalQuery.FixedSample
