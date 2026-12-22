module

public import TrueFourCycleRestoreActualLeafCoupling
public import TrueFourCycleNativePortLifeNoAtom
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Filter Set Finset
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity
open JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookSingleSurvival.Catalog
open scoped Classical
noncomputable section

/-- Equality of the two catalogue lists is used here, not the
    chronological permutation at the rank seam. This cast only changes
    the type of a private coordinate, without changing its value. -/
def restoreTaggedPrivateLife {g : Graph} {os ext : List Offer} {N : Type*} {B : ℕ}
    (ban : Finset Offer) (hExt : ext=trimOffers os ban)
    (idx : N) (e : HostEdge g) (d : ℕ) (f : Address N g ext B→ℝ) : ℝ := by
  subst ext
  exact effectivePortLifeOnBlock (os:=os) (B:=B) ban e d (f∘attachAddressTag idx)

theorem restore_rebased_tagged_life_of_bit {g : Graph} {os ext : List Offer} {N : Type*} {B : ℕ}
    (ban : Finset Offer) (hExt : ext=trimOffers os ban)
    (idx : N) (e : HostEdge g) (d : ℕ) (f : Address N g ext B→ℝ)
    (t : ℝ) (ht : t≤2) (hne : t≠restoreTaggedPrivateLife ban hExt idx e d f) :
    (timed f catalog nextCall (d+1) (rootCall idx {e}) t).2=true ↔
      t<restoreTaggedPrivateLife ban hExt idx e d f := by
  subst ext
  exact (restore_private_tagged_life_readout ban idx e d f t ht).trans
    ⟨fun h=>lt_of_le_of_ne h hne,le_of_lt⟩

theorem restore_rebased_tagged_life_law {g : Graph} {os ext : List Offer} {B : ℕ}
    {N J : Type*} [Fintype N] [Fintype J]
    (ban : Finset Offer) (hExt : ext=trimOffers os ban) (e : J→HostEdge g) (d : ℕ) :
    let O := Address J g ext B
    MeasurePreserving
      (fun z : (N→ℝ)×(O→ℝ)=>(z.1,fun j=>restoreTaggedPrivateLife ban hExt j (e j) d z.2))
      ((Measure.pi fun _ : N=>clockMeasure).prod (Measure.pi fun _ : O=>clockMeasure))
      ((Measure.pi fun _ : N=>clockMeasure).prod
        (Measure.pi fun j=>nativeEffectivePortLifeLaw (os:=os) (B:=B) ban d (e j))) := by
  subst ext
  exact restore_private_tagged_marked_port_tape (N:=N) ban e d

theorem restore_real_private_cut_not_tied {g : Graph} {os : List Offer} {B : ℕ}
    {N J : Type*} [Fintype N] [Fintype J] (ban : Finset Offer)
    (e : J→HostEdge g) (d : ℕ) :
    let h := fun j=>nativeEffectivePortLifeLaw (os:=os) (B:=B) ban d (e j)
    ∀ᵐ z ∂((Measure.pi fun _ : N=>clockMeasure).prod (Measure.pi h)),
      (∀ i j,z.1 i≠z.2 j) ∧ (∀ j,(1:ℝ)≠z.2 j) ∧ ∀ j,(0:ℝ)≠z.2 j := by
  intro h
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  let (j : J) : IsProbabilityMeasure (h j) := native_effective_port_life_probability ban d (e j)
  have hNe (t : ℝ) (ht : t<2) : ∀ᵐ y ∂(Measure.pi h),∀ j,t≠y j := by
    apply Filter.eventually_all.mpr
    intro j
    rw [ae_iff]
    simp only [ne_eq,not_not]
    rw [show {a : J→ℝ | t=a j}=Function.eval j ⁻¹' ({t}:Set ℝ) by
      ext a
      exact ⟨Eq.symm,Eq.symm⟩]
    exact Measure.pi_eval_preimage_null _ (native_effective_port_life_no_atom_below_two ban d (e j) ht)
  have hLift : MeasurePreserving (Prod.snd : (N→ℝ)×(J→ℝ)→(J→ℝ))
      ((Measure.pi fun _ : N=>clockMeasure).prod (Measure.pi h)) (Measure.pi h) :=
    ⟨measurable_snd,by rw [Measure.map_snd_prod,measure_univ,one_smul]⟩
  exact (effective_named_clock_not_tied_to_any_death (fun _ : N=>clockMeasure) h).and
    ((hLift.quasiMeasurePreserving.ae (hNe 1 (by norm_num))).and
      (hLift.quasiMeasurePreserving.ae (hNe 0 (by norm_num))))

end
end JSP960.TrueFourCycle
