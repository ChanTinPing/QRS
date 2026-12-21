module

public import TerminalDegreeCensoredProgram
public import TerminalDegreeAdaptiveCensoredJoint
@[expose] public section

/-! Failure censorship never changes the success bit on a completed
trial. This theorem constructs the two usable Chernoff rates from an
unconditional private success rate and a separate private abort budget. -/
namespace JSP960.TerminalDegreeAdaptive
open CriticalQuery CriticalQuery.Predictable
noncomputable section
variable {A : Type*} [Fintype A]

def degreeLowerCertificate (z : Option Bool) : Bool := z == some true
def degreeUpperCertificate (z : Option Bool) : Bool := z != some false

theorem degree_certificate_pointwise (z : Option Bool) (actual : Bool)
    (h : ∀ b,z=some b→actual=b) :
    (degreeLowerCertificate z=true→actual=true) ∧
      (actual=true→degreeUpperCertificate z=true) := by
  cases z with
  | none => simp [degreeLowerCertificate,degreeUpperCertificate]
  | some b =>
    have hb := h b rfl
    subst actual
    cases b <;> simp [degreeLowerCertificate,degreeUpperCertificate]

theorem degree_certificates_from_private
    (P : FiniteLaw A) (raw : A→Bool) (checked : A→Option Bool)
    (q δ e : ℝ)
    (hRawL : (1-δ)*q+e≤probability P (fun a=> raw a=true))
    (hRawU : probability P (fun a=> raw a=true)+e≤(1+δ)*q)
    (hAbort : probability P (fun a=>checked a=none)≤e)
    (hExact : ∀ a b,checked a=some b→ raw a=b) :
    (1-δ)*q≤probability P (fun a=>degreeLowerCertificate (checked a)=true) ∧
      probability P (fun a=>degreeUpperCertificate (checked a)=true)≤(1+δ)*q := by
  have hL := probability_mono P (fun a=> raw a=true)
    (fun a=>degreeLowerCertificate (checked a)=true ∨ checked a=none)
    (by
      intro a ha
      cases hm : checked a with
      | none => exact Or.inr rfl
      | some b =>
        have hb := (hExact a b hm).symm.trans ha
        subst b
        exact Or.inl rfl)
  have hLC := probability_union_le P (fun a=>degreeLowerCertificate (checked a)=true)
    (fun a=>checked a=none)
  have hU := probability_mono P (fun a=>degreeUpperCertificate (checked a)=true)
    (fun a=> raw a=true ∨ checked a=none)
    (by
      intro a ha
      cases hm : checked a with
      | none => exact Or.inr rfl
      | some b =>
        cases b with
        | false => simp [degreeUpperCertificate,hm] at ha
        | true => exact Or.inl (hExact a true hm))
  have hUC := probability_union_le P (fun a=> raw a=true) (fun a=>checked a=none)
  exact ⟨by linarith,by linarith⟩

#print axioms degree_certificates_from_private
end
end JSP960.TerminalDegreeAdaptive
