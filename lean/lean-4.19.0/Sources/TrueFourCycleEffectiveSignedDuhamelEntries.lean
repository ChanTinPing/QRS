module

public import TrueFourCycleEffectiveSignedFixedDuhamel
public import TrueFourCycleEffectiveSignedVolterraRow
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory NormedSpace intervalIntegral
open scoped Interval
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 2000000 in
theorem effective_fixed_signed_duhamel_entries (P : EffectiveEucEnd I) (W : ℝ→EffectiveEucEnd I)
    (hW : Continuous W) {c : ℝ} (hc : 0≤c) (hcap : ∀ s,‖W s‖≤c) (a b : ℝ) (right : Bool) :
    let E := fun s=>effectiveOperatorMatrix (effectiveOrderedEvolution right a W s)
    let F := fun s=>effectiveOperatorMatrix (exp ((-s) • P))
    let R := fun s=>effectiveOperatorMatrix (W s-P)
    ∀ i j, E b i j=F (b-a) i j-(∫ t in a..b,if right then (E t*R t*F (b-t)) i j
      else (F (b-t)*R t*E t) i j) := by
  intro E F R i j
  let U := effectiveOrderedEvolution right a W
  let G := fun s=>exp ((s-b) • P)
  let D := fun s=>W s-P
  have hD : Continuous D := hW.sub continuous_const
  let : NormedAlgebra ℚ (EffectiveEucEnd I) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hG : Continuous G := exp_continuous.comp ((continuous_id.sub continuous_const).smul continuous_const)
  have hU : Continuous U := continuous_iff_continuousAt.mpr
    (fun t=>(effective_ordered_evolution_deriv right a W hW hc hcap t).continuousAt)
  let K := fun s=>if right then U s*D s*G s else G s*D s*U s
  have hK : Continuous K := by
    cases right
    · change Continuous (G * D * U)
      exact (hG.mul hD).mul hU
    · change Continuous (U * D * G)
      exact (hU.mul hD).mul hG
  have hEq : U b=G a-(∫ t in a..b,K t) := effective_fixed_signed_duhamel P W hW hc hcap a b right
  have H := congrArg (effectiveOpEntryCLM i j) hEq
  rw [map_sub,←(effectiveOpEntryCLM i j).intervalIntegral_comp_comm (hK.intervalIntegrable a b)] at H
  have hNeg (s : ℝ) : G s=exp ((-(b-s)) • P) := by
    have HE : s-b=-(b-s) := by ring
    unfold G
    rw [←HE]
  change effectiveOpEntryCLM i j (U b)=_
  rw [H,hNeg]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  change effectiveOperatorMatrix (K s) i j=_
  cases right <;>
    simp only [K,Bool.false_eq_true,ite_false,ite_true,effective_operator_matrix_mul,hNeg,E,F,R,U,D]

#print axioms effective_fixed_signed_duhamel_entries
end
end JSP960.TrueFourCycle
