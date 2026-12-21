module

public import SATEnergyPortPublic
public import SATEnergyRedrawPortAvg
@[expose] public section

/-! From a unit query to the available sum over all marked positions. -/
noncomputable section
open scoped Classical NNReal BoundedContinuousFunction
open Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
namespace Response.SATModel.ReverseReport.PortHead
variable {X A J : Type} [Fintype X] [Nonempty X] [Fintype A] [Countable J]

theorem pull_integral (u : A → Option J) (v : ReportLaw A) (b : Bool) (f : UnitTest A)
    (g : CompactPosterior J →ᵇ ℝ)
    (hf : ∀ q : SimplexRow A, 3 + f.val q.val = g (cutRow u q)) :
    (∫ q,g q ∂(cutLaw u (v b) : Measure _)) = 3 + ReportLaw.test v b f := by
  change (∫ q,g q ∂(Measure.map (cutRow u) (v b : Measure _))) = _
  rw [integral_map (cutRow_continuous u).measurable.aemeasurable g.continuous.aestronglyMeasurable]
  simp_rw [← hf]
  rw [integral_add (integrable_const _) (f.cont_read.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  simp [integral_const,ReportLaw.test]

theorem pay (u N : ℕ) (hc : Fintype.card X = u*3) (read : X → ℝ) (b : ℝ)
    (hb : 3 + avg (Probe.uniform X) read = b) :
    (∑ x, (3 + read x)) * (N : ℝ)⁻¹ = 3 * ((u : ℝ)/N) * b := by
  have he : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ht : (Fintype.card X : ℝ) * avg (Probe.uniform X) read = ∑ x,read x := by
    simp only [avg,Probe.uniform,← mul_sum,← mul_assoc,mul_inv_cancel₀ he,one_mul]
  rw [← hb,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,← ht,hc,Nat.cast_mul,Nat.cast_ofNat]
  ring

end Response.SATModel.ReverseReport.PortHead
namespace Response.SATModel.EnergyBridge.WindowTrace.Frame
open ReverseReport ReverseReport.PortHead CensusReturn
set_option maxHeartbeats 500000
variable {Y : Type} [Fintype Y] (s : Frame Y)

def clType (_ : Fin s.u) : PublicType := ⟨3,fun _ => false⟩

theorem group_clause (v : ReportLaw s.colours) (f : UnitTest s.colours) (x : Fin s.u) (i : Fin 3) :
    groupRead s.clType s.clauseWord (newSample s).garden.p (v true) f ⟨s.clType x,i⟩ =
      s.readClause v f i := by
  let : Nonempty (Group s.clType (s.clType x)) := ⟨⟨x,rfl⟩⟩
  let e : Fin s.u ≃ Group s.clType (s.clType x) :=
    ⟨fun j => ⟨j,rfl⟩,fun j => j.val,fun _ => rfl,fun _ => rfl⟩
  unfold groupRead
  rw [dite_eq_left (show Nonempty (Group s.clType (s.clType x)) from inferInstance)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun q => fromWords_eq _ _ _ _ ?_ _ _ _ _
  intro g
  rw [avg_reindex e]
  rfl

theorem group_variable (v : ReportLaw s.colours) (f : UnitTest s.colours)
    (x : s.V) (i : Fin (s.deg x)) :
    groupRead (signType s.deg s.r) s.variableWord (newSample s).garden.p (v false)
        f ⟨signType s.deg s.r x,i⟩ = s.readVariable v f ⟨x,i⟩ := by
  unfold groupRead
  rw [dite_eq_left (show Nonempty (Group (signType s.deg s.r) (signType s.deg s.r x)) from ⟨⟨x,rfl⟩⟩)]
  rfl

#print axioms group_clause
#print axioms group_variable
end Response.SATModel.EnergyBridge.WindowTrace.Frame
