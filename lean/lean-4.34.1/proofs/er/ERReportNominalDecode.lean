module

public import ERReportStarSiblings
public import ERReportPublicTag
@[expose] public section

/-! Branches in the global true uniform-hole mixture use exactly
the star and port from the physical address at the fixed public type.
A mismatching requested port has no witness at all. -/
open scoped Classical BigOperators
open Finset Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph hiding Slots
open Response.SATGraph.Pairing Response.ER.Profile Response.ERLower.Macro
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A : Type} {l k j : ℕ} (r : Slots (j*B l)) (z : Z l)

def nominalMacroAddress : Fin j := ((publicSlotEquiv l j).symm r).1

def nominalStarAddress : Fin (count z) := (positions z ((publicSlotEquiv l j).symm r).2).1

def nominalPortAddress : Fin (z.val+1) := (positions z ((publicSlotEquiv l j).symm r).2).2

theorem nominal_physical_port :
    physicalStarPort (nominalMacroAddress r) z (nominalStarAddress r z) (nominalPortAddress r z) = r := by
  unfold physicalStarPort nominalMacroAddress nominalStarAddress nominalPortAddress
  rw [Prod.eta,(positions z).symm_apply_apply]
  change publicSlotEquiv l j ((publicSlotEquiv l j).symm r) = r
  exact (publicSlotEquiv l j).apply_symm_apply r

theorem physical_type_exact (x : Input l A k j)
    (b : Fin (z.val+1)) :
    publicSlotTag x r = (⟨z,b⟩ : Σ j : Z l, Fin (j.val+1)) ↔
      (x (nominalMacroAddress r)).1 = z ∧ nominalPortAddress r z = b := by
  constructor
  · intro h
    have h₁ : (x (nominalMacroAddress r)).1 = z := congrArg Sigma.fst h
    refine ⟨h₁,?_⟩
    unfold publicSlotTag at h
    change (⟨(x (nominalMacroAddress r)).1,
      (positions (x (nominalMacroAddress r)).1 ((publicSlotEquiv l j).symm r).2).2⟩ :
      Σ j : Z l, Fin (j.val+1)) = _ at h
    rw [h₁] at h
    simpa only [nominalPortAddress,Sigma.mk.inj_iff,heq_eq_eq,true_and] using h
  · rintro ⟨h₁,h₂⟩
    change (⟨(x (nominalMacroAddress r)).1,
      (positions (x (nominalMacroAddress r)).1 ((publicSlotEquiv l j).symm r).2).2⟩ :
      Σ j : Z l, Fin (j.val+1)) = _
    rw [h₁]
    exact congrArg (fun b : Fin (z.val+1) => (⟨z,b⟩ : Σ j : Z l, Fin (j.val+1))) h₂

theorem physical_type_condition_event :
    (fun x : Input l A k j => publicSlotTag x r =
      (⟨z,nominalPortAddress r z⟩ : Σ j : Z l, Fin (j.val+1))) =
    (fun x : Input l A k j => (x (nominalMacroAddress r)).1 = z) := by
  funext x
  exact propext ((physical_type_exact r z x _).trans ⟨And.left,fun h => ⟨h,rfl⟩⟩)

theorem wrong_physical_port_never_nominated (b : Fin (z.val+1))
    (wrong : nominalPortAddress r z ≠ b) (x : Input l A k j) :
    publicSlotTag x r ≠ (⟨z,b⟩ : Σ j : Z l, Fin (j.val+1)) :=
  fun hit => wrong ((physical_type_exact r z x b).1 hit).2

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.nominal_physical_port
#print axioms Response.ERLower.ReportFixed.physical_type_exact
#print axioms Response.ERLower.ReportFixed.physical_type_condition_event
