module

public import TrueFourCycleRestoreTagUnit
public import TrueFourCycleRestoreNamedTape
public import TrueFourCycleNativeConePortPack
public import TrueFourCycleEffectivePortNoTies
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset Set
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead JSP960.BookPrivateCavity
open scoped Classical
noncomputable section

variable {g : Graph} {os : List Offer} {B : ℕ} {R : Type*}

theorem restore_private_tagged_life_readout (ban : Finset Offer)
    (tag : R) (e : HostEdge g) (d : ℕ)
    (f : Address R g (trimOffers os ban) B→ℝ) (t : ℝ) (ht : t≤2) :
    (timed f catalog nextCall (d+1) (rootCall tag {e}) t).2=true ↔
      t≤effectivePortLifeOnBlock (os:=os) (B:=B) ban e d (f∘attachAddressTag tag) := by
  rw [restore_tagged_readout_eq_unit]
  let get : EffectiveScopedBase g os B ban→ℝ := fun
    | .inl _=>0
    | .inr (_,a)=>f (attachAddressTag tag a)
  exact routed_outside_bit_eq_le_effective_port_life ban get e d t ht

theorem restore_private_tagged_marked_port_tape
    {N J : Type*} [Fintype N] [Fintype J] (ban : Finset Offer)
    (e : J→HostEdge g) (d : ℕ) :
    let O := Address J g (trimOffers os ban) B
    MeasurePreserving
      (fun z : (N→ℝ)×(O→ℝ)=>(z.1,fun j=>
        effectivePortLifeOnBlock (os:=os) (B:=B) ban (e j) d (z.2∘attachAddressTag j)))
      ((Measure.pi fun _ : N=>clockMeasure).prod (Measure.pi fun _ : O=>clockMeasure))
      ((Measure.pi fun _ : N=>clockMeasure).prod
        (Measure.pi fun j=>nativeEffectivePortLifeLaw (os:=os) (B:=B) ban d (e j))) := by
  intro O
  let A := Address Unit g (trimOffers os ban) B
  let μ : Measure (A→ℝ) := Measure.pi (fun _ : A=>clockMeasure)
  let law (j : J) := nativeEffectivePortLifeLaw (os:=os) (B:=B) ban d (e j)
  let death (j : J) := effectivePortLifeOnBlock (os:=os) (B:=B) ban (e j) d
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  letI : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have hB := restore_tagged_banks_preserve (g:=g) (os:=trimOffers os ban) (B:=B) (R:=J) clockMeasure
  have hD (j : J) : Measurable (death j) := measurable_effective_port_life_on_block ban (e j) d
  have hL : MeasurePreserving (fun f : J→A→ℝ=>fun j=>death j (f j))
      (Measure.pi fun _ : J=>μ) (Measure.pi law) :=
    ⟨measurable_pi_lambda _ (fun j=>(hD j).comp (measurable_pi_apply j)),
      effective_lifetime_map_of_independent_ports (fun _ : J=>μ) death hD⟩
  exact (MeasurePreserving.id _).prod (hL.comp hB)

end
end JSP960.TrueFourCycle
