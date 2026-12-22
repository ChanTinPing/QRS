module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleAdjacentNativePortTail
public import TrueFourCycleEffectiveSelectedLifetime
@[expose] public section

/-! The cutoff equality is null throughout the physical time interval;
the only allowed fixed atom is at the sentinel, well outside it. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookJointSurvival
open JSP960.BookPrivateCavity JSP960.BookJointSurvival.Timeline MeasureTheory Set
open scoped ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer} {B : ℕ}

theorem native_private_port_no_physical_atom
    (ban : Finset Offer) (e : HostEdge g) (d : ℕ) (t : ℝ) (ht : t<2) :
    (nativeEffectivePortLifeLaw (os:=os) (B:=B) ban d e) {t}=0 := by
  classical
  let O := Address Unit g (trimOffers os ban) B
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  let f : (O→ℝ)→ℝ := effectivePortLifeOnBlock ban e d
  let μ := Measure.pi (fun _ : O=>clockMeasure)
  let q (a : O) : Set (O→ℝ) := (fun x : O→ℝ=>x a) ⁻¹' {t}
  have hSub : f ⁻¹' {t}⊆⋃ a,q a := by
    intro x hx
    change f x=t at hx
    let times := ((catalog (outsideSingleCall ban B e)).toFinset.filter
      (fun a => (timed x catalog nextCall d (nextCall a) (x a)).2 = true)).image x
    change (insert 2 times).min' (Finset.insert_nonempty _ _) = t at hx
    have hh := Finset.min'_mem (insert 2 times) (Finset.insert_nonempty _ _)
    rw [hx] at hh
    rcases Finset.mem_insert.mp hh with hs|hs
    · exact ((ne_of_lt ht) hs).elim
    · obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hs
      exact mem_iUnion.mpr ⟨a,ha⟩
  have hZero (a : O) : μ (q a)=0 := by
    unfold μ q
    rw [effective_pi_coordinate_marginal]
    exact measure_singleton t
  have hU : μ (⋃ a,q a)=0 := measure_iUnion_null hZero
  unfold nativeEffectivePortLifeLaw
  rw [Measure.map_apply (measurable_effective_port_life_on_block ban e d) (measurableSet_singleton t)]
  exact le_antisymm ((measure_mono hSub).trans_eq hU) bot_le

theorem native_port_strict_lifetime_tail_eq_clipped_call_mass
    (ban : Finset Offer) (e : HostEdge g) (d : ℕ) (t : ℝ) (ht : t<2) :
    (nativeEffectivePortLifeLaw (os:=os) (B:=B) ban d e) (Ioi t)=
      callMass (outsideSingleCall (os:=os) ban B e) (d+1) t := by
  let μ := nativeEffectivePortLifeLaw (os:=os) (B:=B) ban d e
  have he : Ici t=({t}:Set ℝ)∪Ioi t := by
    ext x
    simp only [mem_Ici,mem_union,mem_singleton_iff,mem_Ioi]
    exact ⟨fun hx=> (eq_or_lt_of_le hx).elim (fun he=>Or.inl he.symm) Or.inr,
      fun hx=>hx.elim (fun he=>le_of_eq he.symm) le_of_lt⟩
  have hd : Disjoint ({t}:Set ℝ) (Ioi t) := by
    simp
  have h := native_port_life_tail_eq_clipped_call_mass (os:=os) (B:=B) ban e d t ht.le
  change μ (Ici t)=_ at h
  have hAtom : μ ({t}:Set ℝ)=0 := native_private_port_no_physical_atom ban e d t ht
  rw [he,measure_union hd measurableSet_Ioi,hAtom,zero_add] at h
  exact h

end
end JSP960.TrueFourCycle
