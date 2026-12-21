module

public import TrueFourCycleFreshShortPhysicalTrunkWalk
public import TrueFourCycleFreshShortTrunkTail
public import TrueFourCycleFreshShortFieldDebtLedger
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Filter NormedSpace MeasureTheory
open JSP960.TerminalDegreeAdaptive JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped BigOperators Classical Topology
noncomputable section

private theorem off_short_linearMap_coordinates {I : Type*} [Fintype I] [DecidableEq I]
    (L : OffShortEnd I) (v : I→ℝ) (e : I) :
    L v e = ∑ f,L (Pi.single f 1) e*v f := by
  have hv : v=∑ f : I,v f • (Pi.single f (1:ℝ) : I→ℝ) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply,Pi.smul_apply,smul_eq_mul]
  calc
    _ = L (∑ f : I, v f • (Pi.single f (1:ℝ) : I→ℝ)) e :=
      congrArg (fun g : I→ℝ=>L g e) hv
    _ = _ := by
      simp only [map_sum,ContinuousLinearMap.map_smul,Finset.sum_apply,Pi.smul_apply,
        smul_eq_mul,mul_comm]

/-- For a true local field at the final call, the unrestricted earlier
physical trunk has the exact signed exponential limit at each horizon.
The leading fork and its final minus are retained outside this sum. -/
theorem off_short_actual_trunk_field_limit
    (G : Graph) (T : Finset Offer) (hw : ∀ t∈T,Eligible G t)
    (h S u : ℝ) (M : ℕ) (g : ℕ→CutEdge G→ℝ) (e : CutEdge G) :
    let v := fun f : CutEdge G => ∑ m∈Finset.range M,(-u)^m*g m f
    let A := physicalTransition G T hw h
    Tendsto (fun J : ℕ => ∑ j∈Finset.range J, ((j.factorial:ℝ)⁻¹*(-(S-u))^j)*
        offFreshShortPhysicalTrunkWalk G T hw h v j e)
      atTop (𝓝 (∑ f,(exp ℝ ((-(S-u)) • A)) (Pi.single f 1) e*v f)) := by
  intro v A
  simp_rw [off_fresh_actual_short_trunk_walk_is_power]
  rw [←off_short_linearMap_coordinates]
  exact off_fresh_signed_trunk_power_series A (S-u) v e

end
end JSP960.TrueFourCycle
