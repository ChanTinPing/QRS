module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleNativeConePortPack
public import TrueFourCycleOpenWedgeTransport
@[expose] public section

/-! The native clipped exterior lifetime really has the tested private
singleton tail with its specified finite depth. Removing a virtual
never-offered closure changes no actual single-port clock law. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.Replay
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set
open scoped ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g g' : Graph} {os : List Offer} {B : ℕ}

theorem effective_port_block_tail_is_replay
    (ban : Finset Offer) (e : HostEdge g) (d : ℕ)
    (f : Address Unit g (trimOffers os ban) B→ℝ) (t : ℝ) (ht : t≤2) :
    t≤effectivePortLifeOnBlock ban e d f ↔
      ((callScan (outsideSingleCall (os:=os) ban B e) (d+1) t).run f).2=true := by
  let get : EffectiveScopedBase g os B ban→ℝ := Sum.elim (fun _=>0) (fun z=>f z.2)
  have h := routed_outside_bit_eq_le_effective_port_life ban get e d t ht
  rw [effective_port_life_is_its_block] at h
  have hg : (fun a=>get (.inr (e,a)))=f := rfl
  unfold routedOutsideBit at h
  rw [hg] at h
  have hp := congrArg Prod.snd (timed_reads f catalog nextCall (d+1)
    (outsideSingleCall (os:=os) ban B e) t)
  exact h.symm.trans (Iff.of_eq (congrArg (fun z : Bool=>z=true) hp))

theorem native_port_life_tail_eq_clipped_call_mass
    (ban : Finset Offer) (e : HostEdge g) (d : ℕ) (t : ℝ) (ht : t≤2) :
    (nativeEffectivePortLifeLaw (os:=os) (B:=B) ban d e) (Ici t)=
      callMass (outsideSingleCall (os:=os) ban B e) (d+1) t := by
  unfold nativeEffectivePortLifeLaw callMass
  rw [Measure.map_apply (measurable_effective_port_life_on_block ban e d) measurableSet_Ici]
  apply congrArg ((PriorityClockLaw.clockMeasure clockMeasure :
    Measure (Address Unit g (trimOffers os ban) B→ℝ)))
  ext f
  exact effective_port_block_tail_is_replay ban e d f t ht

theorem native_real_port_life_tail_ignores_virtual_host
    (h : g.toFinset⊆g'.toFinset) (ban : Finset Offer)
    (hReal : ∀ T : OfferType (trimOffers os ban),∀ e∈T.val.edges,e∈g.toFinset)
    (e : HostEdge g) (d : ℕ) (t : ℝ) (ht : t≤2) :
    (nativeEffectivePortLifeLaw (os:=os) (B:=B) ban d (closureHostEdge h e)) (Ici t)=
      callMass (outsideSingleCall (os:=os) ban B e) (d+1) t := by
  rw [native_port_life_tail_eq_clipped_call_mass ban _ d t ht]
  have hEq : outsideSingleCall (os:=os) ban B (closureHostEdge h e)=
      closureCall h (outsideSingleCall (os:=os) ban B e) := by
    simp [outsideSingleCall,closureCall,rootCall]
  rw [hEq]
  exact closure_callMass h hReal _ _ _

theorem dummy_native_port_is_sentinel
    (ban : Finset Offer) (e : HostEdge g)
    (he : ∀ T : OfferType (trimOffers os ban),e.val∉T.val.edges)
    (d : ℕ) (get : Address Unit g (trimOffers os ban) B→ℝ) :
    effectivePortLifeOnBlock ban e d get=2 := by
  have hNil : catalog (outsideSingleCall (os:=os) ban B e)=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    obtain ⟨_,_,x,hx,hX⟩ := catalog_mem.mp ha
    rw [outside_single_focus,Finset.mem_singleton] at hx
    exact he a.2 (hx ▸ hX)
  simp [effectivePortLifeOnBlock,hNil]

end
end JSP960.TrueFourCycle
