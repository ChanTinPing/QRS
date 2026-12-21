module

public import TrueFourCycleEffectiveRelativeCorePairedField
public import BookPrivateCavitySameMStaticTrueDegreeGateCanonicalPredictorBridge
public import BookPrivateCavitySameMStaticTrueDegreeGateParameterNormalized
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory Filter JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators ENNReal Topology
noncomputable section
variable {E T : Type} [DecidableEq T]

set_option maxHeartbeats 1300000 in
theorem effective_gate_zero_hit_plain_depth (C : Catalog (E:=E) (T:=T)) (τ : T)
    (n : ℕ) (e : E) (a : T) (t : ClockWindow) :
    C.degGateDepth τ 0 n e a t=C.depthHit (n+1) e a t := by
  letI : Fact ((0:ℝ≥0∞)≤1) := ⟨by simp⟩
  rw [Catalog.degGateDepth,degree_gate_regular_hit_toReal_integral C _ n e a _
    (fun f=>degree_gate_regular_mass_continuous C τ 0 n f (some a))]
  rw [clipTime_of_mem t.2]
  change (∫ x in (0:ℝ)..(t:ℝ),
      (C.gatedMass (degreeGateFixedTypeClock τ 0) n (C.left e a) (some a) x).toReal *
      (C.gatedMass (degreeGateFixedTypeClock τ 0) n (C.right e a) (some a) x).toReal)=_
  rw [Catalog.depthHit]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le t.2.1] at hx
  have hX : x∈Set.Icc (0:ℝ) 1 := ⟨hx.1,hx.2.trans t.2.2⟩
  have hO (f : E) : 0≤C.omit (C.depthHit n) f a x := by
    unfold Catalog.omit
    exact Finset.prod_nonneg (fun q _=>sub_nonneg.mpr ((depthHit_bounds C n f q x hX).2.trans hX.2))
  simp_rw [degree_gate_zero_native_mass_equals_private C τ n _ (some a) x hX,
    tape_survival_omit C n _ a x hX,ENNReal.toReal_ofReal (hO _)]

theorem effective_gate_zero_depthmap_shift (C : Catalog (E:=E) (T:=T)) (τ : T)
    (n : ℕ) [Fact ((0:ℝ≥0∞)≤1)] :
    C.degreeGateDepthMap τ 0 n = C.depthMap (n+1) := by
  ext t j
  exact effective_gate_zero_hit_plain_depth C τ n j.1 j.2 t

theorem effective_gate_zero_depthmap_converges_to_plain (C : Catalog (E:=E) (T:=T))
    (τ : T) [Fact ((0:ℝ≥0∞)≤1)] (M : C(ClockWindow, (E×T)→ℝ))
    (hM : Tendsto C.depthMap atTop (𝓝 M)) :
    Tendsto (C.degreeGateDepthMap τ 0) atTop (𝓝 M) := by
  have h := hM.comp (tendsto_add_atTop_nat 1)
  exact h.congr (fun n=>(effective_gate_zero_depthmap_shift C τ n).symm)

#print axioms effective_gate_zero_depthmap_converges_to_plain
end
end JSP960.TrueFourCycle

