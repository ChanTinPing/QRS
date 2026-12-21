module

public import ERReportStarPhysical
public import ERReportOpen
@[expose] public section

/-! The omitted root port and the siblings use one and the same
physical star indexing. There is no second independent numbering
for the observed sibling positions. -/
open scoped Classical BigOperators
open Finset Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph hiding Slots
open Response.SATGraph.Pairing Response.ER.Profile Response.ERLower.Macro
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A : Type} {l k j : ℕ} (i : Fin j) (z : Z l) (s : Fin (count z))

theorem physicalStarPort_injective : Function.Injective (physicalStarPort i z s) := by
  intro a b h
  exact congrArg Prod.snd ((positions z).symm.injective
    (congrArg Prod.snd ((physicalBlockIndex l j).injective h)))

theorem actualStarPort_mem (b : Fin (z.val+1)) :
    physicalStarPort i z s b ∈ actualStarAddresses i z s :=
  mem_image.mpr ⟨b,mem_univ _,rfl⟩

def actualStarSiblings (b : Fin (z.val+1)) :
    OtherPorts b ≃ SiblingSlots (actualStarAddresses i z s) (physicalStarPort i z s b) :=
  Equiv.ofBijective (fun u => ⟨physicalStarPort i z s u.val,
      ⟨actualStarPort_mem i z s u.val, fun h => u.property (physicalStarPort_injective i z s h)⟩⟩)
    ⟨fun x y h => Subtype.ext (physicalStarPort_injective i z s (congrArg Subtype.val h)),by
      intro y
      obtain ⟨a,_,h⟩ := mem_image.mp y.property.1
      exact ⟨⟨a,fun he => y.property.2 (h.symm.trans (congrArg (physicalStarPort i z s) he))⟩,Subtype.ext h⟩⟩

theorem actualStarSiblings_socket (b : Fin (z.val+1)) (u : OtherPorts b) :
    (actualStarSiblings i z s b u).val = physicalStarPort i z s u.val := rfl

theorem actualStarSiblings_tag (b : Fin (z.val+1)) (u : OtherPorts b)
    (x : Input l A k j) (old : Fin (count z) → Star l A k z) (w : Star l A k z) :
    attachedWord (actualStarAddresses i z s) (physicalStarPort i z s b)
      (labels (replaceTrueStar i z s x old w)) (actualStarSiblings i z s b u) =
      (w u.val).tag :=
  replace_true_port_read i z s x old w u.val

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.actualStarSiblings
#print axioms Response.ERLower.ReportFixed.actualStarSiblings_tag
