module

public import TrueFourCycleRestoreNativeTapeCoupling
public import TrueFourCycleNativeTaggedRowBridge
public import TrueFourCycleEffectiveNamedPortTape
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.Eager JSP960.BookJointSurvival.FirstRead
open JSP960.BookJointSurvival.Timeline
open scoped Classical
noncomputable section

variable {g : Graph} {os : List Offer} {B : ℕ} {R : Type*}

theorem restore_attached_tagged_address (a : Address R g os B) :
    attachAddressTag a.1.root (unitAddressOfTagged a)=a := by
  rcases a with ⟨⟨tag,h,f,p⟩,u⟩
  rfl

def restoreUnitBankEquiv :
    R × Address Unit g os B ≃ Address R g os B where
  toFun z := attachAddressTag z.1 z.2
  invFun a := (a.1.root,unitAddressOfTagged a)
  left_inv z := by
    rcases z with ⟨tag,a⟩
    exact Prod.ext rfl (tag_unitAddress_exact tag a)
  right_inv := restore_attached_tagged_address

theorem restore_tagged_readout_eq_unit
    (tag : R) (e : HostEdge g) (f : Address R g os B→ℝ) (k : ℕ) (t : ℝ) :
    (timed f catalog nextCall k (rootCall tag {e}) t).2 =
      (timed (f∘attachAddressTag tag) catalog nextCall k (rootCall () {e}) t).2 := by
  rw [congrArg Prod.snd (timed_reads f catalog nextCall k (rootCall tag {e}) t),
    congrArg Prod.snd (timed_reads (f∘attachAddressTag tag) catalog nextCall k (rootCall () {e}) t)]
  have hcat := attach_tag_catalog tag (rootCall (os:=os) (L:=B) () {e})
  change catalog (rootCall (os:=os) (L:=B) tag {e})=_ at hcat
  rw [hcat]
  exact scanner_answer_under_exact_address_renaming (attachAddressTag tag)
    (catalog∘nextCall) (catalog∘nextCall) (fun a=>by
      simp only [Function.comp_apply,attach_tag_next,attach_tag_catalog]) f k t _

/-- These are actual disjoint private addresses indexed by the root
    tag. A coordinate in two different blocks would have two root
    identities on the same Call, impossible by construction. -/
theorem restore_tagged_banks_preserve [Fintype R]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun f : Address R g os B→ℝ=>fun (i : R) (u : Address Unit g os B)=>
      f (attachAddressTag i u))
      (Measure.pi (fun _ : Address R g os B=>μ))
      (Measure.pi (fun _ : R=>Measure.pi (fun _ : Address Unit g os B=>μ))) := by
  let e : R × Address Unit g os B ≃ Address R g os B := restoreUnitBankEquiv
  have hE := measurePreserving_piCongrLeft
    (fun _ : R×Address Unit g os B=>μ) e.symm
  have hC := effective_physical_ports_curry_preserves
    (fun _ : R×Address Unit g os B=>μ)
  exact hC.comp hE

end
end JSP960.TrueFourCycle
