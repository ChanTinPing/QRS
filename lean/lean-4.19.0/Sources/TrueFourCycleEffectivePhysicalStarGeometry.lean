module

public import TrueFourCycleEffectivePhysicalAnchorNativePower
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical
noncomputable section

theorem effective_physical_spoke_nonempty (g : Graph) (u : GraphVertex g) :
    Nonempty (effectivePhysicalSpoke g u) := by
  have hu : u.1∈graphEndpoints g := u.2
  change u.1∈(g.toFinset.image Prod.fst) ∪ (g.toFinset.image Prod.snd) at hu
  rw [Finset.mem_union] at hu
  rcases hu with h|h
  · obtain ⟨e,he,hu⟩ := Finset.mem_image.mp h
    exact ⟨⟨⟨e,he⟩,Or.inl hu⟩⟩
  · obtain ⟨e,he,hu⟩ := Finset.mem_image.mp h
    exact ⟨⟨⟨e,he⟩,Or.inr hu⟩⟩

theorem effective_physical_spoke_card_le (N : ℕ) (g : Graph) (u : GraphVertex g)
    (hSort : ∀ e∈g.toFinset,e.1<e.2) (hN : ∀ e∈g.toFinset,e.2<N) :
    Fintype.card (effectivePhysicalSpoke g u)≤N := by
  classical
  let f (e : effectivePhysicalSpoke g u) : Fin N :=
    ⟨offEndpoint u.1 e.1.1,by
      have hb := hN e.1.1 e.1.2
      have hs := hSort e.1.1 e.1.2
      unfold offEndpoint
      split <;> omega⟩
  have hf : Function.Injective f := by
    intro e s hes
    have he := (star_edge_offEndpoint u.1 e.1.1 (hSort e.1.1 e.1.2) e.2).1
    have hh := (star_edge_offEndpoint u.1 s.1.1 (hSort s.1.1 s.1.2) s.2).1
    have hOff : offEndpoint u.1 e.1.1 = offEndpoint u.1 s.1.1 := congrArg Fin.val hes
    apply Subtype.ext
    apply Subtype.ext
    rw [←he,←hh,hOff]
  simpa using Fintype.card_le_of_injective f hf

#print axioms effective_physical_spoke_card_le
end
end JSP960.TrueFourCycle
