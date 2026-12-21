module

public import TrueFourCycleIndependentOffShortSoleAliasAtlasPrefixResource
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- For the actual two local selected resources, exact shared index
one pins their common formal endpoint to the first shared positive
birth or the local initial seed. Both actual outgoing resources
therefore retain it, whether their outgoing choices coincide or not. -/
theorem off_short_actual_local_shared_anchor
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (hUnique : ∀ t∈C.roster,∀ u∈C.roster,t.c=u.c→t=u)
    (e f : Edge) (he : e∈C.graph) (hf : f∈C.graph)
    (σ : Offer) (s t : Edge) (A B : DegreeGateWord) (x : ℕ)
    (hA : degreeGateResourceAddress C hs e he=(σ,s)::A)
    (hB : degreeGateResourceAddress C hs f hf=(σ,t)::B)
    (hCut : ∀ i,DegreeGateSharedIndex ((σ,s)::A) ((σ,t)::B) i↔i<1)
    (hxE : x∈({e.1,e.2}:Finset ℕ)) (hxF : x∈({f.1,f.2}:Finset ℕ)) :
    ∃ (e₀ f₀ : Edge) (W V : List (Offer×Edge)),
      OffShortAtlasArm C e₀ W e ∧ OffShortAtlasArm C f₀ V f ∧
      offShortAtlasPaintArm C W=A ∧ offShortAtlasPaintArm C V=B ∧
      x∈({e₀.1,e₀.2}:Finset ℕ) ∧ x∈({f₀.1,f₀.2}:Finset ℕ) ∧
      (∀ q∈W,x∈({q.2.1,q.2.2}:Finset ℕ)) ∧
      (∀ q∈V,x∈({q.2.1,q.2.2}:Finset ℕ)) := by
  obtain ⟨e₀,he₀,hes,W,hW,hWA⟩ :=
    off_short_actual_atlas_prefix_resource C hs [(σ,s)] A e he hA
  obtain ⟨f₀,hf₀,hft,V,hV,hVB⟩ :=
    off_short_actual_atlas_prefix_resource C hs [(σ,t)] B f hf hB
  have hDown (g : Edge) (hg : g∈C.graph) (u : Edge)
      (h : degreeGateResourceAddress C hs g hg=[(σ,u)]) : 1≤g.2 := by
    have H := (C.ord g hg).1
    omega
  have hX : x≤e₀.2 ∧ x≤f₀.2 := by
    rcases off_short_actual_endpoint_birth_on_spine C hs e he x hxE with hx|⟨a,ha,hxa⟩
    · exact ⟨hx.trans (hDown e₀ he₀ s hes),hx.trans (hDown f₀ hf₀ t hft)⟩
    rcases off_short_actual_endpoint_birth_on_spine C hs f hf x hxF with hx|⟨b,hb,hxb⟩
    · exact ⟨hx.trans (hDown e₀ he₀ s hes),hx.trans (hDown f₀ hf₀ t hft)⟩
    have haR := (degree_gate_ancestral_births_geom C hs e he).1 (List.mem_toFinset.mpr ha)
    have hbR := (degree_gate_ancestral_births_geom C hs f hf).1 (List.mem_toFinset.mpr hb)
    have hEq := hUnique a haR b hbR (hxa.trans hxb.symm)
    subst b
    obtain ⟨i,hi,hLen⟩ := off_short_actual_common_formal_birth_shared_index C hs e f he hf a haR ha hb
    rw [hA,hB] at hi
    have hi0 : i=0 := by have := (hCut i).mp hi; omega
    rw [hi0] at hLen
    have hStrict := off_short_ancestral_birth_is_strict_cone C hs e he a haR ha
    rw [hA] at hStrict
    have hParent : (degreeGateOfferAddress C hs a haR).1=[] :=
      List.length_eq_zero_iff.mp hLen
    obtain ⟨u,L,hL⟩ := hStrict
    rw [hParent] at hL
    have hSig : (degreeGateOfferAddress C hs a haR).2=σ := by
      simp only [List.nil_append] at hL
      exact congrArg Prod.fst (List.cons.inj hL).1
    have hMark : degreeGateOfferAddress C hs a haR=([],σ) := Prod.ext hParent hSig
    exact ⟨(hxa ▸ off_short_actual_first_exit_top_of_root_mark C hs e₀ he₀ σ s hes a haR hMark).le,
      (hxa ▸ off_short_actual_first_exit_top_of_root_mark C hs f₀ hf₀ σ t hft a haR hMark).le⟩
  obtain ⟨hxe,hxW⟩ := off_short_actual_atlas_anchor_persistence C e₀ e W hW x hX.1 hxE
  obtain ⟨hxf,hxV⟩ := off_short_actual_atlas_anchor_persistence C f₀ f V hV x hX.2 hxF
  exact ⟨e₀,f₀,W,V,hW,hV,hWA,hVB,hxe,hxf,hxW,hxV⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
