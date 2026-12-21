module

public import ERReportNominalDecode
public import ERReportFullNomination
@[expose] public section

/-! The support of the actual uniform-hole mixture picks the real
macro type and port. On that support the type guard used by D2 is
exactly one fixed public macro degree, with no extra hidden test. -/
open scoped Classical BigOperators
open Finset Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph hiding Slots
open Response.SATGraph.Pairing Response.ER.Profile Response.ERLower.Macro
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A : Type} [Fintype A] {d : ℝ} {l k j m H : ℕ} {hd : 0 < d}
    {stars : Stars l A k} {rev : A → A} {a : ℝ}
    (B₀ : Buffer hd stars rev j m H a)
    [NeZero (2*H)] [Nonempty (Slots (j*B l))]

abbrev ERPublicSlotType (l : ℕ) := Σ z : Z l, Fin (z.val+1)

def actualTagOnPublic (r : Slots (j*B l)) (x : Fin j → Z l) : ERPublicSlotType l :=
  let idx := (publicSlotEquiv l j).symm r
  ⟨x idx.1,(positions (x idx.1) idx.2).2⟩

theorem supported_physical_nomination_port (r : Slots (j*B l)) (z : Z l) (b : Fin (z.val+1))
    (help : 0 < (actualNominationLaw B₀.trial actualTagOnPublic).w
      (r,(⟨z,b⟩ : ERPublicSlotType l))) :
    nominalPortAddress r z = b := by
  by_contra nope
  have null : prob B₀.trial.original
      (keep (publicNomination B₀.trial actualTagOnPublic r
        (⟨z,b⟩ : ERPublicSlotType l))) = 0 := by
    have eq : (keep (publicNomination B₀.trial actualTagOnPublic r (⟨z,b⟩ : ERPublicSlotType l))).bit =
        fun _ => (0:ℝ) := by
      funext x
      have no : ¬ publicNomination B₀.trial actualTagOnPublic r (⟨z,b⟩ : ERPublicSlotType l) x :=
        wrong_physical_port_never_nominated r z b nope (B₀.trial.raw x)
      simp [keep,no]
    rw [prob,eq,avg_const]
  have zero : (actualNominationLaw B₀.trial actualTagOnPublic).w (r,(⟨z,b⟩ : ERPublicSlotType l)) = 0 := by
    change (Probe.uniform (Slots (j*B l))).w r *
      (prob B₀.trial.original (keep (publicNomination B₀.trial actualTagOnPublic r (⟨z,b⟩ : ERPublicSlotType l))) *
        prob (typedNomination B₀.trial actualTagOnPublic r (⟨z,b⟩ : ERPublicSlotType l))
          (keep (stageNamedHole B₀.trial r))) /
      (((2*H:ℕ):ℝ)/Fintype.card (Slots (j*B l))) = 0
    rw [null]
    simp
  linarith

omit [NeZero (2 * H)] [Nonempty (Slots (j * B l))] in
theorem physical_nomination_type_guard (r : Slots (j*B l)) (z : Z l) :
    (publicNomination B₀.trial actualTagOnPublic r (⟨z,nominalPortAddress r z⟩ : ERPublicSlotType l)) =
    (fun x => (B₀.trial.raw x (nominalMacroAddress r)).1 = z) := by
  funext x
  exact congrFun (physical_type_condition_event r z) (B₀.trial.raw x)

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.supported_physical_nomination_port
#print axioms Response.ERLower.ReportFixed.physical_nomination_type_guard
