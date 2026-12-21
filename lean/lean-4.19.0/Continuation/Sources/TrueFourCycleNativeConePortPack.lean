module

public import TrueFourCycleNativeBothConeEndpointLives
public import TrueFourCycleNativeEffectivePortLifeMeasurable
public import TrueFourCycleEffectiveUsedPassiveTape
public import TrueFourCycleEffectiveProbeEvent
@[expose] public section

/-! Pack the original native single effective tape into the exact
named marks, all required port lifetimes, and the distinct closure
lifetime. The pack uses edge identities, not any homogeneous law. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer} {B L : ℕ}

def nativePathPort (sp : Fin (L+1)→HostEdge g) (ri : Fin L→HostEdge g) :
    EffectivePathLifeKey L→HostEdge g := Sum.elim sp ri

theorem native_path_port_injective
    (v : ℕ) (xs : Fin (L+1)↪ℕ) (hV : ∀ i,v≠xs i)
    (sp : Fin (L+1)→HostEdge g) (ri : Fin L→HostEdge g)
    (hSp : ∀ i,(sp i).val=coneSpoke v xs i) (hRi : ∀ i,(ri i).val=coneRim xs i) :
    Function.Injective (nativePathPort sp ri) := by
  intro a b h
  have he := congrArg Subtype.val h
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      change (sp a).val=(sp b).val at he
      rw [hSp,hSp] at he
      exact congrArg Sum.inl (coneSpoke_injective v xs hV he)
    | inr b =>
      change (sp a).val=(ri b).val at he
      rw [hSp,hRi] at he
      exact (coneSpoke_ne_coneRim v xs hV a b he).elim
  | inr a =>
    cases b with
    | inl b =>
      change (ri a).val=(sp b).val at he
      rw [hRi,hSp] at he
      exact (coneSpoke_ne_coneRim v xs hV b a he.symm).elim
    | inr b =>
      change (ri a).val=(ri b).val at he
      rw [hRi,hRi] at he
      exact congrArg Sum.inr (coneRim_injective xs he)

theorem native_closure_separate_from_every_path_port
    (v : ℕ) (xs : Fin (L+1)↪ℕ) (hV : ∀ i,v≠xs i) (hL : 2≤L)
    (sp : Fin (L+1)→HostEdge g) (ri : Fin L→HostEdge g)
    (hSp : ∀ i,(sp i).val=coneSpoke v xs i) (hRi : ∀ i,(ri i).val=coneRim xs i)
    (clos : HostEdge g) (hC : clos.val=conePathClosure xs) :
    ∀ i,nativePathPort sp ri i≠clos := by
  rintro (i|i) h
  · have he : (sp i).val=clos.val := congrArg Subtype.val h
    rw [hSp,hC] at he
    exact conePathClosure_not_spoke v xs hV (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩)
  · have he : (ri i).val=clos.val := congrArg Subtype.val h
    rw [hRi,hC] at he
    exact conePathClosure_not_rim xs hL (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩)

def nativeEffectivePortLifeLaw (ban : Finset Offer) (d : ℕ) (e : HostEdge g) : Measure ℝ :=
  Measure.map (effectivePortLifeOnBlock (os:=os) (B:=B) ban e d)
    (PriorityClockLaw.clockMeasure clockMeasure)

instance native_effective_port_life_probability (ban : Finset Offer) (d : ℕ) (e : HostEdge g) :
    IsProbabilityMeasure (nativeEffectivePortLifeLaw (os:=os) (B:=B) ban d e) := by
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  letI : IsProbabilityMeasure (PriorityClockLaw.clockMeasure
      (I:=Address Unit g (trimOffers os ban) B) clockMeasure) := by
    unfold PriorityClockLaw.clockMeasure
    infer_instance
  unfold nativeEffectivePortLifeLaw
  exact isProbabilityMeasure_map (measurable_effective_port_life_on_block ban e d).aemeasurable

def nativeEffectiveConePortPack (ban : Finset Offer) (d : ℕ)
    (τ : Fin L→OfferType os) (sp : Fin (L+1)→HostEdge g) (ri : Fin L→HostEdge g) (clos : HostEdge g)
    (x : EffectiveScopedBase g os B ban→ℝ) : EffectiveProbeTape L×ℝ :=
  ((fun j=>x (.inl (τ j)),fun i=>effectivePortLife ban x (nativePathPort sp ri i) d),
    effectivePortLife ban x clos d)

set_option maxHeartbeats 6500000 in
theorem native_effective_cone_port_pack_preserves
    (ban : Finset Offer) (d : ℕ)
    (τ : Fin L→OfferType os) (sp : Fin (L+1)→HostEdge g) (ri : Fin L→HostEdge g)
    (clos : HostEdge g) (hτ : Function.Injective τ) (hR : Function.Injective (nativePathPort sp ri))
    (hC : ∀ i,nativePathPort sp ri i≠clos) :
    MeasurePreserving (nativeEffectiveConePortPack (B:=B) ban d τ sp ri clos)
      (PriorityClockLaw.clockMeasure clockMeasure)
      (((Measure.pi fun _ : Fin L=>clockMeasure).prod
        (Measure.pi fun i : EffectivePathLifeKey L =>
          nativeEffectivePortLifeLaw (os:=os) (B:=B) ban d (nativePathPort sp ri i))).prod
        (nativeEffectivePortLifeLaw (os:=os) (B:=B) ban d clos)) := by
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let eN : Fin L↪OfferType os := ⟨τ,hτ⟩
  let eP : EffectivePathLifeKey L↪HostEdge g := ⟨nativePathPort sp ri,hR⟩
  have h := effective_used_named_active_and_passive_deaths_preserve
    (fun _ : EffectiveScopedBase g os B ban=>clockMeasure) eN eP clos hC
    (fun e=>effectivePortLifeOnBlock (os:=os) (B:=B) ban e d)
    (fun e=>measurable_effective_port_life_on_block ban e d)
  simpa only [eN,eP,nativeEffectiveConePortPack,nativeEffectivePortLifeLaw,
    effective_port_life_is_its_block,PriorityClockLaw.clockMeasure] using h

end
end JSP960.TrueFourCycle
