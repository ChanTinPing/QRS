module

public import TrueFourCycleIndependentOffFreshSoleRepeat
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy

/-- Converse to deleting the redundant terminal copy. A simple
painted core, together with the two different terminal formal
positions, suffices for exactly one collision on the full support. -/
theorem off_fresh_sole_pair_of_delete_inj {F V : Type*} {paint : F→V}
    {U : Set F} {b c : F} (hb : b∈U) (hc : c∈U) (hbc : b≠c)
    (hPaint : paint b=paint c) (hInj : Set.InjOn paint (U\{c})) :
    OffFreshSolePair paint U b c := by
  refine ⟨hb,hc,hbc,hPaint,?_⟩
  have hb' : b∈U\{c} := ⟨hb,by simpa only [Set.mem_singleton_iff] using hbc⟩
  intro x hx y hy hEq
  by_cases hxc : x=c
  · subst x
    by_cases hyc : y=c
    · exact Or.inl hyc.symm
    · exact Or.inr (Or.inr ⟨rfl,
        hInj ⟨hy,by simpa only [Set.mem_singleton_iff] using hyc⟩ hb'
          (hEq.symm.trans hPaint.symm)⟩)
  · have hx' : x∈U\{c} := ⟨hx,by simpa only [Set.mem_singleton_iff] using hxc⟩
    by_cases hyc : y=c
    · subst y
      exact Or.inr (Or.inl ⟨hInj hx' hb' (hEq.trans hPaint.symm),rfl⟩)
    · exact Or.inl (hInj hx' ⟨hy,by simpa only [Set.mem_singleton_iff] using hyc⟩ hEq)

#print axioms off_fresh_sole_pair_of_delete_inj
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
