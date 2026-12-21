module

public import TrueFourCycleIndependentOffShortSoleAliasRimPaintNodup
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- Physical parent-address length increases at each selected formal
birth. Thus all births in a post-σ arm occur strictly after the
initial local shared index, including on common initial exit. -/
theorem off_short_actual_atlas_postbirth_parent_depth
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (s f : Edge) (W : List (Offer×Edge)) (hW : OffShortAtlasArm C s W f) :
    ∀ hs₀ : s∈C.graph,∀ t g,(t,g)∈W→∀ ht : t∈C.roster,
      (degreeGateResourceAddress C hs s hs₀).length≤
      (degreeGateOfferAddress C hs t ht).1.length := by
  induction hW with
  | empty => intro hs₀ t g hh; simp at hh
  | step ha hChild hTail ih =>
    rename_i a e f W
    intro hS t g hG ht
    have he : e∈C.graph := by
      rcases hChild with rfl|rfl
      · exact (C.live a ha).2.2
      · exact (C.live a ha).2.1
    rcases List.mem_cons.mp hG with hG|hG
    · cases hG
      exact le_rfl
    · refine le_trans ?_ (ih he t g hG ht)
      rw [off_short_actual_atlas_child_address C hs a ha e he hChild,List.length_append]
      exact Nat.le_add_right _ _

/-- The two post-σ lists have disjoint formal newborn labels, not
just disjoint types. A repeated top would be the same formal birth
and would supply an extra shared raw index. -/
theorem off_short_actual_alias_postbirth_top_disjoint
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (hUnique : ∀ t∈C.roster,∀ u∈C.roster,t.c=u.c→t=u)
    (s t e f : Edge) (hs₀ : s∈C.graph) (ht₀ : t∈C.graph)
    (he : e∈C.graph) (hf : f∈C.graph) (W V : List (Offer×Edge))
    (hW : OffShortAtlasArm C s W e) (hV : OffShortAtlasArm C t V f)
    (h0 : (degreeGateResourceAddress C hs s hs₀).length=1)
    (hCut : ∀ i,DegreeGateSharedIndex (degreeGateResourceAddress C hs e he)
      (degreeGateResourceAddress C hs f hf) i↔i<1) :
    Disjoint (W.map (fun z=>z.1.c)).toFinset (V.map (fun z=>z.1.c)).toFinset := by
  have hAfter (a : Offer) (g : Edge) (h : (a,g)∈W) (ha : a∈C.roster) :
      1≤(degreeGateOfferAddress C hs a ha).1.length := h0 ▸
        off_short_actual_atlas_postbirth_parent_depth C hs s e W hW hs₀ a g h ha
  have hDis := off_short_actual_alias_rim_postbirths_disjoint C hs s t e f
    hs₀ ht₀ he hf W V hW hV hCut hAfter
  apply Finset.disjoint_left.mpr
  intro j hJ hJ'
  obtain ⟨⟨u,g⟩,hu,huJ⟩ := List.mem_map.mp (List.mem_toFinset.mp hJ)
  obtain ⟨⟨v,k⟩,hv,hvJ⟩ := List.mem_map.mp (List.mem_toFinset.mp hJ')
  obtain ⟨huR,_⟩ := off_short_actual_atlas_arm_step_cone C hs s e W hW hs₀ he u g hu
  obtain ⟨hvR,_⟩ := off_short_actual_atlas_arm_step_cone C hs t f V hV ht₀ hf v k hv
  have hEq : u=v := hUnique u huR v hvR (huJ.trans hvJ.symm)
  have hU : u∈(W.map Prod.fst).toFinset := List.mem_toFinset.mpr (List.mem_map.mpr ⟨(u,g),hu,rfl⟩)
  have hV' : u∈(V.map Prod.fst).toFinset := List.mem_toFinset.mpr (List.mem_map.mpr ⟨(v,k),hv,hEq.symm⟩)
  exact Finset.disjoint_left.mp hDis hU hV'

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
