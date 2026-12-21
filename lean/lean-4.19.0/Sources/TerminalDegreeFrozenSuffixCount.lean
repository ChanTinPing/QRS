module

public import TerminalDegreeFrozenMarkerAttachment
public import TerminalDegreeActualSuffixChart
@[expose] public section

/-! Sharp count for one old label at the tip of a **literal** anchored
suffix, with no independently assigned clock or boundary. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open JSP960.BookPrivateCavity.SameM JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival Catalog Visits PriorCompetition ScaffoldClosure SeedAndAncestors PathLayout
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem degree_parent_chart_fresh {g : Graph} {U : Finset ℕ} {last : Option ℕ}
    {zs : List ℕ} {es : List Edge} {os : List Offer}
    (h : degreeParentChart g U last zs es os) : degreeFreshAlong U zs := by
  induction zs generalizing U last es os with
  | nil => trivial
  | cons z zs ih =>
    cases es with
    | nil => cases os <;> contradiction
    | cons e es =>
      cases os with
      | nil => contradiction
      | cons T os =>
        exact ⟨h.1.2.2.1,ih h.2⟩

theorem degree_actual_frozen_suffix_at_cut
    {K n q L : ℕ} {σ D : ℝ} {R : Type*} {g : Graph} {os : List Offer}
    (hCut : ¬t4RootedBoundedSizeBad K σ n g)
    (hn : 0<(n:ℝ)) (hp : 0<t4CutP n) (hp1 : t4CutP n≤1)
    (hD : D=(n:ℝ)*(t4CutP n)^2)
    (hD1 : 1≤D) (hSmall : D^(L+1)≤(n:ℝ)*t4CutP n) (hL : 0<L)
    (hi : ∀ T∈os,Eligible g T) (c : Call R g os q)
    (a : List (OfferType os)) (U : Finset ℕ) (hU : focusInside c U)
    (hReg : Regular (physicalCall c))
    (w : Fin n) (S : Finset (List (OfferType os)))
    (hSize : (degreeFocusVertices (follow c a)).card+L+1≤K)
    (hBoundary : ∀ x∈degreeFocusVertices (follow c a),x<n)
    (hRange : ∀ T∈os,∀ x∈faceVerts T,x<n)
    (hWitness : ∀ b∈S,b.length=L+1 ∧
      ∃ (get : Address R g os q→ℝ) (fuel : ℕ) (t : ℝ) (born : Address R g os q→ℕ),
        pathConditions get fuel c t (a++b) ∧
        (∀ o∈ancestryAddresses c (a++b),BornOver o (born o)) ∧
        degreeFreshAlong U ((ancestryAddresses c (a++b)).map born) ∧
        ((ancestryAddresses (follow c a) b).map born).getLast?=some w.val) :
    (S.card:ℝ) ≤
      (Fintype.card (DegreeRolePlan ((degreeFocusVertices (follow c a)).card+L+1) (L+1)):ℝ)*(n:ℝ)^σ := by
  classical
  let B := degreeFocusVertices (follow c a)
  let erase (xs : List (OfferType os)) : List Offer := xs.map Subtype.val
  have hiE : Function.Injective erase := List.map_injective_iff.mpr (fun _ _ h=>Subtype.ext h)
  rw [←card_image_of_injective S hiE]
  apply degree_long_words_count_at_cut hCut hSize hn hp hp1 hD hD1 hSmall hL
    (degreeFrozenMarkerMap B w hBoundary) (S.image erase)
  intro word hword
  obtain ⟨b,hb,rfl⟩:=mem_image.mp hword
  obtain ⟨hB,get,fuel,t,born,hP,hZ,hFresh,hMark⟩:=hWitness b hb
  obtain ⟨_,es,hC⟩ := degree_actual_marked_suffix_chart hi c a b fuel t get hReg hP U hU born hZ hFresh
  let zs := (ancestryAddresses (follow c a) b).map born
  have hlen : zs.length=L+1 := by simp only [zs,List.length_map,ancestry_length,hB]
  have hRan : ∀ x∈zs,x<n := by
    intro x hx
    obtain ⟨o,ho,hx⟩:=List.mem_map.mp hx
    have hOld : o∈ancestryAddresses c (a++b) := by
      rw [degree_ancestry_append]
      exact List.mem_append_right _ ho
    obtain ⟨p,q,_,hV⟩:=hZ o hOld
    apply hRange o.2.val (List.mem_toFinset.mp o.2.2)
    simp [hV,←hx]
  exact degree_actual_long_marker_attachment g B none zs es (erase b) hC
    (degree_parent_chart_fresh hC) hlen hBoundary hRan w hMark

#print axioms degree_actual_frozen_suffix_at_cut
end
end JSP960.TerminalDegreeAdaptive
