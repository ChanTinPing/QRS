module

public import TrueFourCycleThinOriginalSectorReadout
public import TrueFourCycleIndependentOffNativePhysicalCoverage
public import TrueFourCycleIndependentOffNativeOrdinaryRepeatPartition
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Separate formal exposing endpoints are contained in one actual offer.
Equal painted focuses give at most two distinct images. -/
theorem off_thin_native_disjoint_loss
    {T : Finset Offer} {d : ℕ} {base : Offer} {z : DegreeGateHostMarkedObject}
    (J : OffNativeOrderedMarkLift T d base z) :
    let S := degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d
    let hs := degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d
    let A := offExposeEndpoints (degreeGateBirthParent J.t)
    let B := offExposeEndpoints (degreeGateBirthParent J.u)
    let U := offShortFormalPairSupport S hs J.t J.u J.ht J.hu
    Disjoint A B → 1≤U.card-(U.image S.φ).card ∧
      (A.image S.φ=B.image S.φ → 2≤U.card-(U.image S.φ).card) := by
  intro S hs A B U hDis
  have hAU : A∪B⊆U := off_native_exposed_inside_positive_support S hs J.t J.u J.ht J.hu
  have hCardA : A.card=2 := off_native_birth_parent_card J.t
  have hCardB : B.card=2 := off_native_birth_parent_card J.u
  have hFour : (A∪B).card=4 := by
    rw [Finset.card_union_of_disjoint hDis,hCardA,hCardB]
  have hLt : S.physical J.t=z.2.2 := congrArg Prod.snd J.addrLeft
  have hRt : S.physical J.u=z.2.2 := congrArg Prod.snd J.addrRight
  let Q : Finset ℕ := {z.2.2.a,z.2.2.b,z.2.2.c}
  have hAq : A.image S.φ⊆Q := by
    have H := off_native_type_contains_painted_parent S J.t J.ht
    simpa only [A,Q,hLt] using H
  have hBq : B.image S.φ⊆Q := by
    have H := off_native_type_contains_painted_parent S J.u J.hu
    simpa only [B,Q,hRt] using H
  have hMap : (A∪B).image S.φ⊆Q := by
    rw [Finset.image_union]
    exact Finset.union_subset hAq hBq
  have hQ : Q.card≤3 := by
    unfold Q
    apply (Finset.card_insert_le _ _).trans
    have hPair := Finset.card_insert_le z.2.2.b ({z.2.2.c}:Finset ℕ)
    simp only [Finset.card_singleton] at hPair
    omega
  refine ⟨(off_native_disjoint_focus_repeat_threshold S.φ _ U Q hAU hFour hMap hQ).1,?_⟩
  intro hSame
  have hA₂ : (A.image S.φ).card≤2 := Finset.card_image_le.trans_eq hCardA
  have hEqMap : (A∪B).image S.φ⊆A.image S.φ := by
    rw [Finset.image_union,←hSame]
    exact Finset.union_subset (Finset.Subset.refl _) (Finset.Subset.refl _)
  exact (off_native_disjoint_focus_repeat_threshold S.φ _ U (A.image S.φ) hAU hFour hEqMap
    (hA₂.trans (by norm_num))).2 hA₂

theorem off_thin_native_disjoint_classification
    (equal tipOld : Bool) (loss m cutoff : ℕ) (hLoss : 1≤loss)
    (hEqual : equal=true→2≤loss) :
    let s := offSecondSector false false equal tipOld loss m cutoff
    (s=.disjointOne ↔ equal=false ∧ loss=1) ∧
    (s=.disjointTwo ↔ equal=true ∧ loss=2) ∧
    (s=.disjointDirty ↔ (equal=false ∧ 2≤loss) ∨ (equal=true ∧ 3≤loss)) := by
  intro s
  have hLoss₀ : ¬loss=0 := by omega
  cases equal <;> by_cases h₁ : loss=1 <;> by_cases h₂ : loss=2 <;>
    simp_all [s,offSecondSector] <;> omega

#print axioms off_thin_native_disjoint_loss
#print axioms off_thin_native_disjoint_classification
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
