module

public import TrueFourCycleHigherOffPhysicalRimProjection
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival Finset
open scoped Classical
noncomputable section

private theorem higher_off_anchor_at_extra {m : ℕ} (L : BirthLog m) (e : Edge) (h : e∈L.extra) :
    higherOffBirthAnchor L e=e := by
  have he := (Finset.mem_sdiff.mp h).1
  have hNone : L.resourceParent e=none := by
    unfold BirthLog.resourceParent
    split
    · rename_i hx
      obtain ⟨⟨i,b⟩,hr⟩ := hx
      exact ((Finset.mem_sdiff.mp h).2 (hr ▸ bornResource_ordinary L i b)).elim
    · rfl
  rw [higherOffBirthAnchor,dite_eq_left he,hNone]

private theorem subset_good_pair {A B : Finset (Fin 4)} (h : A⊆B)
    (hB : B.card≤2 ∧ ¬isOppositeRimPair B) :
    A.card≤2 ∧ ¬isOppositeRimPair A := by
  have hc := Finset.card_le_card h
  refine ⟨hc.trans hB.1,?_⟩
  intro hA
  have ha : A.card=2 := by rcases hA with rfl|rfl <;> decide
  have he : A=B := Finset.eq_of_subset_of_card_le h (by omega)
  exact hB.2 (he ▸ hA)

def higherOffActualRimPalette {m : ℕ} (L : BirthLog m)
    (root : Fin 4↪ℕ) (extra : Edge) : Finset (Fin 4) :=
  Finset.univ.filter (fun i=>higherOffPhysicalRim root i∈higherOffExceptionalPalette L extra)

/-- Both endpoints nonroot. There are at most the two original homes;
if both occur, their common earlier corner is a genuine seed root. -/
theorem higher_off_nonroot_extra_actual_rim_block {m : ℕ} (L : BirthLog m)
    (root : Fin 4↪ℕ) (hInit : L.initial=Finset.univ.map root) (i j : Fin m)
    (hUV : L.rank (L.label j)≤L.rank (L.label i))
    (hE : L.extra={edge (L.label j) (L.label i)})
    (hNotRim : ∀ k,higherOffPhysicalRim root k≠edge (L.label j) (L.label i)) :
    let B := higherOffActualRimPalette L root (edge (L.label j) (L.label i))
    B.card≤2 ∧ ¬isOppositeRimPair B := by
  intro B
  let u := L.label j
  let v := L.label i
  let a := higherOffBirthAnchor L (pivotResource L j)
  let b := higherOffBirthAnchor L (pivotResource L i)
  have hEcol : higherOffBirthAnchor L (edge u v)=edge u v :=
    higher_off_anchor_at_extra L _ (by simp [hE,u,v])
  have hDecode (q : Fin 4) (hq : q∈B) :
      ∃ z,L.rank z<L.rank v ∧ edge u z∈L.ordinary ∧ edge v z∈L.ordinary ∧
        (higherOffPhysicalRim root q=a ∨ higherOffPhysicalRim root q=b) := by
    have hqP := (Finset.mem_filter.mp hq).2
    obtain ⟨z,_,hz,hU,hV,hQ⟩ := higher_off_palette_colour_decoded L u i hUV hE hqP
    refine ⟨z,hz,hU,hV,?_⟩
    rcases hQ with hBad|hA|hB
    · rw [hEcol] at hBad
      exact (hNotRim q hBad).elim
    · exact Or.inl (hA.trans (higher_off_exceptional_ordinary_u_home L i j z hUV hz.le hE hU))
    · exact Or.inr hB
  have hCards : (B.map ⟨higherOffPhysicalRim root,higher_off_physical_rim_injective root⟩).card≤
      ({a,b}:Finset Edge).card := by
    apply Finset.card_le_card
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨_,_,_,_,h⟩ := hDecode q hq
    simpa using h
  rw [Finset.card_map] at hCards
  refine ⟨hCards.trans Finset.card_le_two,?_⟩
  intro hOpp
  have hContr {q r : Fin 4} (hneq : q≠r) (hq : q∈B) (hr : r∈B)
      (hAB : B={q,r}) : False := by
    obtain ⟨z,hz,hU,hV,hqC⟩ := hDecode q hq
    obtain ⟨_,_,_,_,hrC⟩ := hDecode r hr
    have hne := fun h => hneq (higher_off_physical_rim_injective root h)
    have hUhome := higher_off_exceptional_ordinary_u_home L i j z hUV hz.le hE hU
    have hVhome := higher_off_anchor_before_extra_has_home L u v hUV hE i _ hV
      (by rw [L.resourceRank_edge,max_eq_left hz.le])
      ((higher_off_incident_edge_iff ..).mpr (Or.inl rfl))
    have hab : a≠b := by
      intro h
      rcases hqC with qA|qB <;> rcases hrC with rA|rB <;> exact hne (by aesop)
    have hzSeed := higher_off_distinct_corner_anchors_force_seed_corner L u v z
      hUV hz.le hE hU hV (fun h=>hab (hUhome.symm.trans (h.trans hVhome)))
    have hIu := higher_off_anchor_contains_seed_corner L z hzSeed _ (L.ordinaryWithin hU)
      ((higher_off_incident_edge_iff ..).mpr (Or.inr rfl))
    have hIv := higher_off_anchor_contains_seed_corner L z hzSeed _ (L.ordinaryWithin hV)
      ((higher_off_incident_edge_iff ..).mpr (Or.inr rfl))
    rw [hUhome] at hIu
    rw [hVhome] at hIv
    have hqZ : higherOffIncident z (higherOffPhysicalRim root q) := by
      rcases hqC with h|h
      · rw [h]; exact hIu
      · rw [h]; exact hIv
    have hrZ : higherOffIncident z (higherOffPhysicalRim root r) := by
      rcases hrC with h|h
      · rw [h]; exact hIu
      · rw [h]; exact hIv
    exact (higher_off_rim_homes_with_same_seed_corner root z (hInit ▸ hzSeed) q r hqZ hrZ).2
      (hAB ▸ hOpp)
  rcases hOpp with h|h
  · exact hContr (q:=0) (r:=2) (by decide) (by simp [h]) (by simp [h]) h
  · exact hContr (q:=1) (r:=3) (by decide) (by simp [h]) (by simp [h]) h

theorem higher_off_root_extra_actual_rim_block {m : ℕ} (L : BirthLog m)
    (root : Fin 4↪ℕ) (hInit : L.initial=Finset.univ.map root) (i : Fin m) (u : Fin 4)
    (hUV : L.rank (root u)≤L.rank (L.label i))
    (hE : L.extra={edge (root u) (L.label i)})
    (hNotRim : ∀ k,higherOffPhysicalRim root k≠edge (root u) (L.label i)) :
    let B := higherOffActualRimPalette L root (edge (root u) (L.label i))
    B.card≤2 ∧ ¬isOppositeRimPair B := by
  intro B
  let v := L.label i
  let w := root u
  let a := higherOffBirthAnchor L (pivotResource L i)
  have hEcol : higherOffBirthAnchor L (edge w v)=edge w v :=
    higher_off_anchor_at_extra L _ (by simp [hE,w,v])
  have ha : a∈L.seed := higher_off_home_before_extra_is_seed L w v hUV hE i le_rfl
  have haV := (Finset.mem_filter.mp (L.seedWithin ha)).2
  rw [hInit] at haV
  obtain ⟨x,_,hx⟩ := Finset.mem_map.mp haV.1
  obtain ⟨y,_,hy⟩ := Finset.mem_map.mp haV.2
  have haE : a=edge (root x) (root y) := by
    rw [hx,hy,edge_of_le (L.hostCanonical _ (Finset.mem_filter.mp (L.seedWithin ha)).1).le]
  have haRootEq {j : Fin 4} (h : higherOffPhysicalRim root j=a) :
      higherOffRimPair j=({x,y}:Finset (Fin 4)) := by
    apply Finset.map_injective root
    have hc := congrArg edgeEnds (h.trans haE)
    simpa [higherOffPhysicalRim,higherOffRimPair,edgeEnds_edge] using hc
  have hSub : B⊆higherOffCornersBlock u {x,y} := by
    intro q hq
    have hqP := (Finset.mem_filter.mp hq).2
    obtain ⟨z,_,hz,hU,hV,hQ⟩ := higher_off_palette_colour_decoded L w i hUV hE hqP
    have hvHome := higher_off_anchor_before_extra_has_home L w v hUV hE i _ hV
      (by rw [L.resourceRank_edge,max_eq_left hz.le])
      ((higher_off_incident_edge_iff ..).mpr (Or.inl rfl))
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases hQ with hBad|hCol|hVCol
    · rw [hEcol] at hBad
      exact (hNotRim q hBad).elim
    · have hw : w∈L.initial := by rw [hInit]; exact Finset.mem_map.mpr ⟨u,Finset.mem_univ _,rfl⟩
      rcases higher_off_exceptional_root_u_side L w v z hw hUV hz.le hE hU hV with hSame|⟨hzRoot,huZ⟩
      · exact Or.inl (haRootEq (hCol.trans (hSame.trans hvHome)))
      · have hzRoot' := hzRoot
        rw [hInit] at hzRoot'
        obtain ⟨k,_,hk⟩ := Finset.mem_map.mp hzRoot'
        have hzA := higher_off_anchor_contains_seed_corner L z hzRoot _ (L.ordinaryWithin hV)
          ((higher_off_incident_edge_iff ..).mpr (Or.inr rfl))
        rw [hvHome] at hzA
        change higherOffIncident z a at hzA
        rw [haE,←hk] at hzA
        have hkPair : k∈({x,y}:Finset (Fin 4)) := by
          rcases (higher_off_incident_edge_iff ..).mp hzA with h|h
          · simp [root.injective h]
          · simp [root.injective h]
        refine Or.inr ⟨k,hkPair,?_⟩
        apply Finset.map_injective root
        have hc := congrArg edgeEnds (hCol.trans huZ)
        rw [←hk] at hc
        simpa [higherOffPhysicalRim,higherOffRimPair,edgeEnds_edge,w] using hc
    · exact Or.inl (haRootEq hVCol)
  exact subset_good_pair hSub (higher_off_rooted_corner_block_adjacency u x y)

#print axioms higher_off_root_extra_actual_rim_block
#print axioms higher_off_nonroot_extra_actual_rim_block
end
end JSP960.TrueFourCycle
