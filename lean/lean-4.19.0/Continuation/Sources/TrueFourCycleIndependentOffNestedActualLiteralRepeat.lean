module

public import TrueFourCycleIndependentOffNestedActualInjectiveObstruction
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set JSP960.TrueFourCycle JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- A genuinely admitted nested pair of the same type cannot have
injective paint on its full positive support. The tree suffix is
read on the actual ancestor address, with no assumed repeated label. -/
theorem off_short_native_nested_actual_not_injective
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (T : Finset Offer) (d : ℕ) (root : Edge)
    (t u : Offer) (ht : t∈C.roster) (hu : u∈C.roster)
    (τ : Offer) (P : DegreeGateWord) (q : Edge) (R : DegreeGateWord)
    (hT : degreeGateOfferAddress C hs t ht=(P,τ))
    (hU : degreeGateOfferAddress C hs u hu=(P++(τ,q)::R,τ))
    (hAdmitted : (P++(τ,q)::R,τ)∈degreeGateDirectRoster T d root none) :
    ¬Set.InjOn C.φ (↑(offShortFormalPairSupport C hs t u ht hu) : Set ℕ) := by
  intro hInj
  let e := degreeGateBirthParent t
  let f := degreeGateBirthParent u
  let he : e∈C.graph := (C.live t ht).1
  let hf : f∈C.graph := (C.live u hu).1
  have hPT : degreeGateResourceAddress C hs e he=P := congrArg Prod.fst hT
  have hPU : degreeGateResourceAddress C hs f hf=P++(τ,q)::R := congrArg Prod.fst hU
  obtain ⟨j,hj,hJ,W,hW,hPaint⟩ :=
    off_short_actual_atlas_prefix_resource C hs P ((τ,q)::R) f hf hPU
  cases hW with
  | empty => simp [offShortAtlasPaintArm] at hPaint
  | step hv hChild hTail =>
    rename_i v p X
    have hRead : (C.physical v,degreeGatePaintEdge C.φ p)::offShortAtlasPaintArm C X=
        (τ,q)::R := hPaint
    obtain ⟨hFirst,hRest⟩ := List.cons.inj hRead
    have hvType : C.physical v=τ := congrArg Prod.fst hFirst
    have hvA : degreeGateOfferAddress C hs v hv=(P,τ) := Prod.ext hJ hvType
    have hvEq := degree_gate_offer_address_injective C hs v t hv ht (hvA.trans hT.symm)
    subst v
    let S := offShortFormalPairSupport C hs t u ht hu
    have hTop : t.c∈S := by
      have hTopList : t.c∈(((t,p)::X).map (fun z : Offer×Edge=>z.1.c)) := by simp
      have hMem := off_short_old_actual_rim_top_mem_support C hs e f e ((t,p)::X)
        (OffShortAtlasArm.step ht hChild hTail) he hf he t.c hTopList
      simpa only [S,offShortFormalPairSupport,Finset.union_comm] using hMem
    have hEarlier : ({t.a,t.b,t.c}:Finset ℕ)⊆S := by
      intro y hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with rfl|rfl|rfl
      · apply off_short_root_fork_support_terminal C hs t u ht hu
        simp [offExposeEndpoints,degreeGateBirthParent]
      · apply off_short_root_fork_support_terminal C hs t u ht hu
        simp [offExposeEndpoints,degreeGateBirthParent]
      · exact hTop
    have huB : u.b∈S := by
      have hh := off_short_root_fork_support_terminal C hs u t hu ht
        (show u.b∈offExposeEndpoints f by simp [f,offExposeEndpoints,degreeGateBirthParent])
      simpa only [S,offShortFormalPairSupport,Finset.union_comm] using hh
    have hEqType : C.physical t=C.physical u :=
      (congrArg Prod.snd hT).trans (congrArg Prod.snd hU).symm
    have hNil := off_short_native_nested_injective_no_intervening_birth C S t u ht hu p hChild
      X hTail hEqType hInj hEarlier huB
    subst X
    have hR : R=[] := by simpa [offShortAtlasPaintArm] using hRest.symm
    subst R
    exact off_short_native_nested_last_type_forbidden T d root q τ P hAdmitted

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
