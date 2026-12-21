module

public import TrueFourCycleIndependentOffNativeNested
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical BigOperators
noncomputable section

private theorem off_second_injective_disjoint_conditions
    (nested shared equal tipOld : Bool) (copies m cutoff : ℕ) :
    offSecondSector nested shared equal tipOld copies m cutoff=.injectiveDisjoint →
      shared=false ∧ copies=0 := by
  unfold offSecondSector
  split_ifs <;> simp_all

/-- A true common real triangle can never yield the zero-repeat
formally-disjoint sector. Only the positive ancestry and the three
real labels of the mark are relevant; no path width is used. -/
theorem off_native_injective_disjoint_empty
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (t u τ : Offer) (ht : t∈C.roster) (hu : u∈C.roster)
    (tip k cutoff : ℕ) (nested : Bool) :
    let e := degreeGateBirthParent t
    let f := degreeGateBirthParent u
    let L := degreeGateAncestralBirths C hs e (C.live t ht).1
    let R := degreeGateAncestralBirths C hs f (C.live u hu).1
    let U := degreeGateEdgeVertices (degreeGatePositiveSupport (L.toFinset∪R.toFinset))
    let A := offExposeEndpoints e
    let B := offExposeEndpoints f
    A.card=2 → B.card=2 → A∪B⊆U →
    (A∪B).image C.φ ⊆ ({τ.a,τ.b,τ.c}:Finset ℕ) →
    offNativeExposureSector C hs t u ht hu tip k cutoff nested ≠ .injectiveDisjoint := by
  intro e f L R U A B hA hB hU hPaint
  intro hSector
  change offSecondSector nested (decide ((A∩B).Nonempty))
    (decide (A.image C.φ=B.image C.φ)) (decide (tip∈U.image C.φ))
    (U.card-(U.image C.φ).card) ((L.length-k)+(R.length-k)) cutoff=.injectiveDisjoint at hSector
  obtain ⟨hShare,hZero⟩ := off_second_injective_disjoint_conditions _ _ _ _ _ _ _ hSector
  have hDisj : Disjoint A B := Finset.disjoint_left.mpr (fun b ha hb =>
    of_decide_eq_false hShare ⟨b,Finset.mem_inter.mpr ⟨ha,hb⟩⟩)
  have hFour : (A∪B).card=4 := by
    rw [Finset.card_union_of_disjoint hDisj,hA,hB]
  have hThree : ({τ.a,τ.b,τ.c}:Finset ℕ).card≤3 := by
    simp [Finset.card_insert_of_not_mem,ne_of_lt τ.ab,ne_of_lt τ.bc,ne_of_lt (τ.ab.trans τ.bc)]
  have hImage (S : Finset ℕ) :
      @Finset.image ℕ ℕ (Classical.decEq ℕ) C.φ S = S.image C.φ := by
    ext v
    simp only [Finset.mem_image]
  have hRep := off_exposing_force_disjoint_repeat C.φ _ _ _ hU hFour
    (by rw [hImage]; exact hPaint) hThree
  rw [hImage,hZero] at hRep
  omega

/-- Reading this impossible sector contributes exactly zero to the
same signed native finite roster, regardless of the contrast field. -/
theorem off_native_impossible_sector_zero {X : Type*} (A : Finset X)
    (s : X → OffSecondSector) (w : X→ℝ)
    (h : ∀ x∈A,s x≠.injectiveDisjoint) :
    (∑ x∈A.filter (fun z=>s z=.injectiveDisjoint),w x)=0 := by
  apply Finset.sum_eq_zero
  intro x hx
  obtain ⟨ha,hs⟩ := Finset.mem_filter.mp hx
  exact (h x ha hs).elim

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
