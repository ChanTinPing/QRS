module

public import TrueFourCycleIndependentOffFreshReducedSupportRead
public import TrueFourCycleIndependentOffFreshNativeAtlasGeometry
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

private theorem off_fresh_list_nodup_of_paint {U V : Type*} (f : U→V) (L : List U)
    (h : (L.map f).Nodup) : L.Nodup := by
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨h₀,h₁⟩ := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨fun hx => h₀ (List.mem_map.mpr ⟨x,hx,rfl⟩),ih h₁⟩

/-- An actual joined physical enumeration of root+trunk and the
reduced arms is enough to establish the sole repeat. This holds for
an empty left outward arm too: the retained meeting label then lies
in the root+trunk list, not in a fictitious extra query. -/
theorem off_fresh_actual_joined_atlas_chart
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (t u : Offer) (ht : t∈S.roster) (hu : u∈S.roster)
    (P A B : List ℕ) (a b c z : ℕ)
    (left : (degreeGateAncestralBirths S hs (degreeGateBirthParent t) (S.live t ht).1).map Offer.c = P++A)
    (right : (degreeGateAncestralBirths S hs (degreeGateBirthParent u) (S.live u hu).1).map Offer.c = P++B++[c])
    (hBC : b≠c) (hab : a≠b) (hac : a≠c)
    (hPaint : S.φ b=S.φ c)
    (hTrunk : ((0::1::P).map S.φ).Nodup)
    (hArms : ((A++B).map S.φ).Nodup)
    (hSep : ((0::1::P).map S.φ).Disjoint ((A++B).map S.φ))
    (hTip : z∉((0::1::(P++A++B)).map S.φ))
    (hLeft : degreeGateBirthParent t=canonicalEdge a b)
    (hRight : degreeGateBirthParent u=canonicalEdge a c)
    (hFace : (S.physical t).edges.toFinset =
      {canonicalEdge (S.φ a) (S.φ b),canonicalEdge (S.φ a) z,canonicalEdge (S.φ b) z}) :
    OffFreshAtlasGeometry S hs t u ht hu := by
  let L := (degreeGateAncestralBirths S hs (degreeGateBirthParent t) (S.live t ht).1).map Offer.c
  let R := (degreeGateAncestralBirths S hs (degreeGateBirthParent u) (S.live u hu).1).map Offer.c
  let F := 0::1::(P++A++B)
  let U := (0::1::(L++R)).toFinset
  have hU : degreeGateEdgeVertices
      (degreeGatePositiveSupport
        ((degreeGateAncestralBirths S hs (degreeGateBirthParent t) (S.live t ht).1).toFinset ∪
         (degreeGateAncestralBirths S hs (degreeGateBirthParent u) (S.live u hu).1).toFinset)) = U :=
    off_fresh_actual_enrolled_union_tops S hs t u ht hu
  have hKeep (w : ℕ) (hMem : w∈U) (hExcl : w≠c) : w∈F := by
    have hL : L=P++A := left
    have hR : R=P++B++[c] := right
    change w∈(0::1::(L++R)).toFinset at hMem
    rw [hL,hR] at hMem
    unfold F
    simp only [List.mem_toFinset,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hMem ⊢
    tauto
  have hParent := (degree_gate_two_mark_positive_ancestry S hs t u ht hu).2.2.1
  have haU : a∈U := by
    rw [←hU]
    refine Finset.mem_biUnion.mpr ⟨canonicalEdge a b,by rw [←hLeft]; exact hParent,?_⟩
    by_cases hh : a≤b
    · simp [canonicalEdge,min_eq_left hh,max_eq_right hh]
    · have hh' : b≤a := le_of_lt (lt_of_not_ge hh)
      simp [canonicalEdge,min_eq_right hh',max_eq_left hh']
  have hbU : b∈U := by
    rw [←hU]
    refine Finset.mem_biUnion.mpr ⟨canonicalEdge a b,by rw [←hLeft]; exact hParent,?_⟩
    by_cases hh : a≤b
    · simp [canonicalEdge,min_eq_left hh,max_eq_right hh]
    · have hh' : b≤a := le_of_lt (lt_of_not_ge hh)
      simp [canonicalEdge,min_eq_right hh',max_eq_left hh']
  have ha : a∈F := hKeep a haU hac
  have hb : b∈F := hKeep b hbU hBC
  have hList : (F.map S.φ).Nodup := by
    have hF : F=(0::1::P)++(A++B) := by simp [F,List.append_assoc]
    rw [hF,List.map_append]
    exact List.nodup_append'.mpr ⟨hTrunk,hArms,hSep⟩
  have hFormal : F.Nodup := off_fresh_list_nodup_of_paint S.φ F hList
  have hMap := (List.nodup_map_iff_inj_on hFormal).mp hList
  have hNo : c∉F := fun hc => hBC (hMap b hb c hc hPaint)
  have hEnum (x : ℕ) : x∈F ↔ x∈((↑U : Set ℕ)\{c}) :=
    off_fresh_reduced_top_support_read L R P A B c left right hNo x
  have hc : c∈U := by
    have hR : R=P++B++[c] := right
    change c∈(0::1::(L++R)).toFinset
    rw [hR]
    simp
  have hInj : Set.InjOn S.φ ((↑U : Set ℕ)\{c}) := by
    intro x hx y hy hxy
    exact hMap x ((hEnum x).mpr hx) y ((hEnum y).mpr hy) hxy
  have hNew : z∉S.φ '' (↑U : Set ℕ) := by
    rintro ⟨x,hx,rfl⟩
    by_cases hxc : x=c
    · subst x
      apply hTip
      rw [←hPaint]
      exact List.mem_map.mpr ⟨b,hb,rfl⟩
    · exact hTip (List.mem_map.mpr ⟨x,(hEnum x).mpr
        ⟨hx,by simpa only [Set.mem_singleton_iff] using hxc⟩,rfl⟩)
  dsimp only [OffFreshAtlasGeometry]
  rw [hU]
  exact ⟨a,b,c,z,((hEnum a).mp ha).1,hab,hac,
    off_fresh_sole_pair_of_delete_inj ((hEnum b).mp hb).1 hc hBC hPaint hInj,
    hNew,hLeft,hRight,hFace⟩

#print axioms off_fresh_actual_joined_atlas_chart
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
