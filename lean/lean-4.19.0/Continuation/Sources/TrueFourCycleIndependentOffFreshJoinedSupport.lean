module

public import TrueFourCycleIndependentOffFreshActualAncestryBlocks
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- Reduced formal support is injective under the actual atlas paint
if its enumerated physical readout is simple. -/
theorem off_fresh_support_injective_of_join_readout
    (S : DegreeGateCoverChart) (J A B : Finset Offer) (c : ℕ)
    (formal physical : List ℕ)
    (hEnum : ∀ x, x∈formal ↔
      x∈((↑(degreeGateBirthVertices (J∪A∪B)) : Set ℕ)\{c}))
    (hFormal : formal.Nodup) (hPaint : formal.map S.φ=physical) (hSimple : physical.Nodup) :
    Set.InjOn S.φ ((↑(degreeGateBirthVertices (J∪A∪B)) : Set ℕ)\{c}) := by
  have hMap : (formal.map S.φ).Nodup := hPaint.symm ▸ hSimple
  have hInj := (List.nodup_map_iff_inj_on hFormal).mp hMap
  intro x hx y hy hxy
  exact hInj x ((hEnum x).mpr hx) y ((hEnum y).mpr hy) hxy

/-- The same joined list checks freshness. Erasing the duplicate
formal stop loses no physical label because the other copy remains. -/
theorem off_fresh_support_tip_of_join_readout
    (S : DegreeGateCoverChart) (J A B : Finset Offer) (b c z : ℕ)
    (formal physical : List ℕ)
    (hEnum : ∀ x, x∈formal ↔
      x∈((↑(degreeGateBirthVertices (J∪A∪B)) : Set ℕ)\{c}))
    (hb : b∈degreeGateBirthVertices (J∪A∪B)) (hbc : b≠c)
    (hEqual : S.φ b=S.φ c) (hPaint : formal.map S.φ=physical) (hTip : z∉physical) :
    z∉S.φ '' (↑(degreeGateBirthVertices (J∪A∪B)) : Set ℕ) := by
  rintro ⟨x,hx,rfl⟩
  by_cases hxc : x=c
  · subst x
    apply hTip
    rw [←hPaint,←hEqual]
    exact List.mem_map.mpr ⟨b,(hEnum b).mpr ⟨hb,by simpa only [Set.mem_singleton_iff] using hbc⟩,rfl⟩
  · apply hTip
    rw [←hPaint]
    exact List.mem_map.mpr ⟨x,(hEnum x).mpr ⟨hx,by simpa only [Set.mem_singleton_iff] using hxc⟩,rfl⟩

#print axioms off_fresh_support_injective_of_join_readout
#print axioms off_fresh_support_tip_of_join_readout
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
