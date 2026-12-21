module

public import ERPriceRefine
@[expose] public section

/-! Approximate a continuous reader by strictly positive readers.
The reference posterior space and its probability measure stay fixed. -/
noncomputable section
namespace Response.ERLower.Information
open Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph ReportFixed
open scoped Classical Topology

variable {A : Type} [Fintype A] {Γ : Channel A} {h : ℕ}

local instance : IsProbabilityMeasure Γ.val := Γ.property

variable {X : Type} [Fintype X] (K : Reader Γ)

def Reader.strict := ∀ a q, 0 < K.read a q

def Reader.soften (s : UnitInterval) : Reader Γ where
  read a := ⟨fun q => (1-s.val) * K.read a q + s.val,by fun_prop⟩
  nonneg a q := add_nonneg
    (mul_nonneg (sub_nonneg.mpr s.property.2) (K.nonneg a q)) s.property.1
  scale a := by
    change (∫ q, (1-s.val) * K.read a q + s.val ∂Γ.val) = 1
    have int := (K.read a).continuous.integrable_of_hasCompactSupport (μ:=Γ.val)
      (HasCompactSupport.of_compactSpace _)
    rw [integral_add (int.const_mul _) (integrable_const _),integral_const_mul,K.scale]
    simp

theorem Reader.soften_strict {s : UnitInterval} (pos : 0 < s.val) : (K.soften s).strict :=
  fun a q => add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr s.property.2) (K.nonneg a q)) pos

theorem Reader.soften_zero : K.soften 0 = K := by
  cases K
  simp [Reader.soften]
  funext a
  exact ContinuousMap.ext fun _ => rfl

variable {U : Type} [TopologicalSpace U] [CompactSpace U] [T2Space U] [SecondCountableTopology U]
    (P : U → Probe.Law X) (cp : ∀ x, Continuous (fun u => (P u).w x))
    (req : X → Fin h → A)

include cp in
theorem soften_cont : Continuous (fun z : UnitInterval × U =>
    bill (K.soften z.1) (observe req (P z.2))) := by
  let F (z : UnitInterval × U) (q : Fin h → Posterior A) :=
    cash (total (weight (K.soften z.1) (observe req (P z.2)) q))
  have cf : Continuous (Function.uncurry F) := by
    apply Real.continuous_mul_log.comp
    apply continuous_finsetSum
    intro x _
    simp only [weight,observe,Reader.likelihood,Reader.soften,ContinuousMap.coe_mk]
    apply Continuous.mul ((cp x).comp (continuous_snd.comp continuous_fst))
    apply continuous_finsetProd
    intro i _
    fun_prop
  unfold bill
  simpa only [Measure.restrict_univ,F] using continuous_parametric_integral_of_continuous
    (μ:=Draw Γ h) (f:=F) cf isCompact_univ

#print axioms soften_cont
end Response.ERLower.Information
