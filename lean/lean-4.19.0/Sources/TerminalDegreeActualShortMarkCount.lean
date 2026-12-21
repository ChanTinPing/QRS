module

public import TerminalDegreeShortSeedWordCount
public import TerminalDegreeFrozenSuffixCount
@[expose] public section

/-! Complete seed-averaged count for short retained actual old-label
paths. Each sampled seed has its own existing cutoff edge and actual
regular singleton root. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open JSP960.BookPrivateCavity.SameM JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival Catalog Visits PriorCompetition ScaffoldClosure SeedAndAncestors PathLayout
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem degree_actual_short_words_at_cut
    {K n q m : ℕ} {σ D : ℝ} {R : Type*} {g : Graph} {os : List Offer}
    (hCut : ¬t4RootedBoundedSizeBad K σ n g) (hk : m+3≤K)
    (hn : 0<(n:ℝ)) (hp : 0<t4CutP n) (hp1 : t4CutP n≤1)
    (hD : D=(n:ℝ)*(t4CutP n)^2) (hD1 : 1≤D)
    (hi : ∀ T∈os,Eligible g T)
    (u w : Fin n) (c : Fin n→Call R g os q)
    (hRange : ∀ T∈os,∀ x∈faceVerts T,x<n)
    (S : Finset (Fin n×List (OfferType os)))
    (hWitness : ∀ a∈S,
      a.1≠u ∧ edge u.val a.1.val∈g.toFinset ∧
      Regular (physicalCall (c a.1)) ∧ focusInside (c a.1) ({u.val,a.1.val}:Finset ℕ) ∧
      a.2.length=m+1 ∧
      ∃ (get : Address R g os q→ℝ) (fuel : ℕ) (t : ℝ) (born : Address R g os q→ℕ),
        pathConditions get fuel (c a.1) t a.2 ∧
        (∀ o∈ancestryAddresses (c a.1) a.2,BornOver o (born o)) ∧
        degreeFreshAlong ({u.val,a.1.val}:Finset ℕ) ((ancestryAddresses (c a.1) a.2).map born) ∧
        ((ancestryAddresses (c a.1) a.2).map born).getLast?=some w.val) :
    (S.card:ℝ) ≤ (Fintype.card (DegreeRolePlan (m+3) (m+1)):ℝ)*(n:ℝ)^σ*D^(m+1) := by
  classical
  let erase (a : Fin n×List (OfferType os)) : Fin n×List Offer := (a.1,a.2.map Subtype.val)
  have hMap : Function.Injective (List.map (fun a : OfferType os=>a.val)) :=
    List.map_injective_iff.mpr (fun _ _ h=>Subtype.ext h)
  have hE : Function.Injective erase := by
    intro a b h
    change (a.1,a.2.map Subtype.val)=(b.1,b.2.map Subtype.val) at h
    have hp := Prod.mk.inj h
    exact Prod.ext hp.1 (hMap hp.2)
  rw [←card_image_of_injective S hE]
  apply degree_short_seed_word_count hCut hk hn hp hp1 hD hD1 u w (S.image erase)
  intro a ha
  obtain ⟨b,hb,rfl⟩:=mem_image.mp ha
  obtain ⟨hSeed,hEdge,hR,hU,hLen,get,fuel,t,born,hP,hBorn,hFresh,hMark⟩:=hWitness b hb
  let zs := (ancestryAddresses (c b.1) b.2).map born
  have hz : zs.length=m+1 := by simp only [zs,List.length_map,ancestry_length,hLen]
  have hzR : ∀ z∈zs,z<n := by
    intro z hz
    obtain ⟨o,ho,hz⟩:=List.mem_map.mp hz
    obtain ⟨p,q,_,hV⟩:=hBorn o ho
    apply hRange o.2.val (List.mem_toFinset.mp o.2.2)
    simp [hV,←hz]
  obtain ⟨es,hChart⟩:=
    degree_actual_ancestry_parent_chart hi (c b.1) get fuel t b.2 hP hR _ none hU
      (by simp) born hBorn hFresh
  exact degree_actual_short_marker_attachment g none zs es (erase b).2 u b.1 w
    (Ne.symm hSeed) hEdge hChart hFresh hz hzR hMark

#print axioms degree_actual_short_words_at_cut
end
end JSP960.TerminalDegreeAdaptive
