module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldDistinctEmptyPacked
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- Read absence in the actual painted compact rim from the very
same full-defect erasure used for its Nodup proof. In particular
one must keep the distinguished omitted slot out of both the rim
and the σ corner being checked. -/
theorem off_short_old_actual_painted_rim_exclusion
    (U : Finset ℕ) (φ : ℕ→ℕ) (b c x : ℕ) (R : List ℕ)
    (hb : b∈U) (hc : c∈U) (hbc : b≠c) (hMeet : φ b=φ c)
    (hDefect : U.card-(U.image φ).card=1)
    (hx : x∈U) (hxc : x≠c) (hxR : x∉R)
    (hU : ∀ j∈R,j∈U) (hcR : c∉R) : φ x∉R.map φ := by
  intro h
  obtain ⟨j,hj,hjX⟩ := List.mem_map.mp h
  have hi := off_short_single_defect_erase_inj U φ b c hb hc hbc hMeet hDefect
  have hjc : j≠c := fun he=>hcR (he ▸ hj)
  have he := hi (Finset.mem_erase.mpr ⟨hjc,hU j hj⟩)
    (Finset.mem_erase.mpr ⟨hxc,hx⟩) hjX
  exact hxR (he ▸ hj)

/-- No old σ corner is a post-σ top on either actual branch.
This is true whether the common anchor is inherited or itself
the σ top. -/
theorem off_short_old_sigma_corner_not_top
    (C : DegreeGateCoverChart) (s e : Edge) (W : List (Offer×Edge))
    (hW : OffShortAtlasArm C s W e) (σ : Offer) (hS : degreeGateBirthChild σ s)
    (x : ℕ) (hx : x∈({σ.a,σ.b,σ.c}:Finset ℕ)) :
    x∉W.map (fun z=>z.1.c) := by
  have hTop := degree_gate_child_top σ s hS
  have hx' : x≤s.2 := by
    rw [hTop]
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact (σ.ab.trans σ.bc).le
    · exact σ.bc.le
    · exact le_rfl
  intro h
  obtain ⟨z,hz,he⟩ := List.mem_map.mp h
  have hr := (off_short_actual_atlas_arm_tops C s e W hW).2 z hz
  omega

/-- Apply the full-footprint paint once to two σ-corner exclusions.
It is not legitimate to use injectivity on all formal labels;
the excluded duplicate c is explicitly filtered out. -/
theorem off_short_old_actual_shared_wheel_two_exclusions
    (U : Finset ℕ) (C : DegreeGateCoverChart) (b c x z : ℕ) (R : List ℕ)
    (hb : b∈U) (hc : c∈U) (hbc : b≠c) (hMeet : C.φ b=C.φ c)
    (hDefect : U.card-(U.image C.φ).card=1)
    (hx : x∈U) (hz : z∈U) (hxc : x≠c) (hzc : z≠c)
    (hxz : x≠z) (hxR : x∉R) (hzR : z∉R)
    (hU : ∀ j∈R,j∈U) (hcR : c∉R) :
    C.φ x∉R.map C.φ ∧ C.φ z∉R.map C.φ ∧ C.φ z≠C.φ x := by
  refine ⟨off_short_old_actual_painted_rim_exclusion U C.φ b c x R hb hc hbc hMeet hDefect
    hx hxc hxR hU hcR,
    off_short_old_actual_painted_rim_exclusion U C.φ b c z R hb hc hbc hMeet hDefect
    hz hzc hzR hU hcR,?_⟩
  intro he
  have hi := off_short_single_defect_erase_inj U C.φ b c hb hc hbc hMeet hDefect
  exact hxz (hi (Finset.mem_erase.mpr ⟨hzc,hz⟩) (Finset.mem_erase.mpr ⟨hxc,hx⟩) he).symm

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
