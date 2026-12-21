module

public import ERReportNominalSupport
public import ERReportNominalWords
@[expose] public section

/-! The denominator for the actual publicly chosen degree has
a fixed positive floor at a fixed factory cutoff. It is not the
rarer physical hole rate and is uniform in the number of macros. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph hiding Slots
open Response.ER.Profile Response.ERLower.Macro
noncomputable section
namespace Response.ERLower.ReportFixed

variable {d : ℝ} (hd : 0 < d) (l : ℕ)

def actualPublicDegreeFloor : ℝ := (univ : Finset (Z l)).inf' univ_nonempty (tag hd l).w

theorem actual_public_degree_floor_pos : 0 < actualPublicDegreeFloor hd l := by
  unfold actualPublicDegreeFloor
  refine (Finset.lt_inf'_iff _).2 ?_
  intro z _
  change 0 < poissonMass d z.val / normalizer d l
  exact div_pos (by unfold poissonMass; positivity) (normalizer_pos hd l)

theorem actual_public_degree_floor_le (z : Z l) :
    actualPublicDegreeFloor hd l ≤ (tag hd l).w z :=
  Finset.inf'_le (tag hd l).w (mem_univ z)

variable {A : Type} [Fintype A] {k j m H : ℕ} {rev : A → A} {a : ℝ}
    {stars : Stars l A k} (B₀ : Buffer hd stars rev j m H a)

theorem actual_nominal_guard_prior (r : Slots (j*B l)) (z : Z l) :
    prob B₀.trial.q (keep (fun x => actualTagOnPublic r (B₀.trial.label x) =
      (⟨z,nominalPortAddress r z⟩ : ERPublicSlotType l))) = (tag hd l).w z := by
  change prob (inventory hd stars j) (keep (fun x => publicSlotTag x r =
    (⟨z,nominalPortAddress r z⟩ : ERPublicSlotType l))) = _
  rw [physical_type_condition_event]
  exact actual_nominal_type_frequency hd stars (nominalMacroAddress r) z

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.actual_public_degree_floor_pos
#print axioms Response.ERLower.ReportFixed.actual_nominal_guard_prior
