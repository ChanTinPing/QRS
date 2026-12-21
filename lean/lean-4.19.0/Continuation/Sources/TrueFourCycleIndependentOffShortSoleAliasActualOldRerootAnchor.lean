module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldRerootExposure
public import TrueFourCycleIndependentOffShortSoleAliasLocalForced
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- Direct actual local defect and anchor. The two local words
are still the ordered raw words, so equality of the exposing
formal resource would imply equality of these words. -/
theorem off_short_old_reroot_actual_defect_anchor
    {G : Graph} {T : Finset Offer}
    (Q : OffShortNativeFootprintData G T)
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (t u : Offer) (ht : t∈C.roster) (hu : u∈C.roster)
    (hLoc : Q.local=offShortFormalPairSupport C hs t u ht hu)
    (hPaint : Q.localPaint=C.φ)
    (hDefect : Q.full.card-(Q.full.image Q.fullPaint).card=1)
    (hRawNe : degreeGateResourceAddress C hs (degreeGateBirthParent t) (C.live t ht).1 ≠
      degreeGateResourceAddress C hs (degreeGateBirthParent u) (C.live u hu).1)
    (hEqual : (offExposeEndpoints (degreeGateBirthParent t)).image C.φ=
      (offExposeEndpoints (degreeGateBirthParent u)).image C.φ) :
    let A := offExposeEndpoints (degreeGateBirthParent t)
    let B := offExposeEndpoints (degreeGateBirthParent u)
    A ≠ B ∧ (A∩B).Nonempty ∧ Q.local.card-(Q.local.image Q.localPaint).card=1 ∧
      ∀ j,¬offFreshActualBadLabelAt Q.start Q.back j := by
  intro A B
  have hParents : degreeGateBirthParent t≠degreeGateBirthParent u := by
    intro h
    apply hRawNe
    congr 1
  have hNe : A≠B := by
    intro hAB
    have hA : t.a∈B := hAB ▸ (by simp [A,offExposeEndpoints,degreeGateBirthParent])
    have hB : t.b∈B := hAB ▸ (by simp [A,offExposeEndpoints,degreeGateBirthParent])
    simp only [B,offExposeEndpoints,degreeGateBirthParent,Prod.fst,Prod.snd,
      Finset.mem_insert,Finset.mem_singleton] at hA hB
    rcases hA with hA|hA <;> rcases hB with hB|hB
    · exact t.ab.ne (hA.trans hB.symm)
    · exact hParents (Prod.ext hA hB)
    · have h₁ := t.ab
      have h₂ := u.ab
      omega
    · exact t.ab.ne (hA.trans hB.symm)
  have hInside : A∪B⊆Q.local := by
    rw [hLoc]
    exact off_native_exposed_inside_positive_support C hs t u ht hu
  have hAlias := (off_short_same_physical_exposure_sole_alias Q A B
    (fun _ h=>hInside (Finset.mem_union_left _ h))
    (fun _ h=>hInside (Finset.mem_union_right _ h)) hNe (by rw [hPaint]; exact hEqual)).mp hDefect
  have hShare : (A∩B).Nonempty := by
    apply Classical.byContradiction
    intro h
    have hd : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro j ha hb
      exact h ⟨j,Finset.mem_inter.mpr ⟨ha,hb⟩⟩
    have h2 := (off_native_equal_actual_repeat_floor C hs t u ht hu hEqual).1 hd
    have h1 := hAlias.1
    rw [hLoc,hPaint] at h1
    change 2≤(offShortFormalPairSupport C hs t u ht hu).card-
      ((offShortFormalPairSupport C hs t u ht hu).image C.φ).card at h2
    omega
  exact ⟨hNe,hShare,hAlias.1,hAlias.2⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
