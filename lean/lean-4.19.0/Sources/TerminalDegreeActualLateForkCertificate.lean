module

public import TerminalDegreeFixedEarlyFoci
@[expose] public section

/-! The fixed late first-extra window uses only two earlier focussed
rows and the diagnosed marks that are already among earlier labels.
The roots are determined by the old words, not by late births. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset Relation JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival Catalog Visits PriorCompetition ScaffoldClosure SeedAndAncestors PathLayout
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {R : Type*} {g : Graph} {os : List Offer} {L : ℕ}

def degreeFrozenForkRoots (c : Call R g os L) (p s : List (OfferType os)) (d j : ℕ)
    (earlier : Finset ℕ) (z y : ℕ) : Finset ℕ :=
  degreeFocusVertices (follow c (p.take d)) ∪ degreeFocusVertices (follow c (s.take j)) ∪
    ({z,y}:Finset ℕ).filter (fun v=>v∈earlier)

theorem degree_clipped_actual_fork_certificate
    (hi : ∀ T∈os,Eligible g T) (c : Call R g os L)
    (get : Address R g os L→ℝ) (fuel : ℕ) (t : ℝ)
    (h a b : List (OfferType os)) (d : ℕ)
    (hL : pathConditions get fuel c t (h++a))
    (hR : pathConditions get fuel c t (h++b))
    (hReg : Regular (physicalCall c)) (U : Finset ℕ) (hU : focusInside c U)
    (born : Address R g os L→ℕ)
    (hZ : ∀ o∈ancestryAddresses c (h++a)++ancestryAddresses c (h++b),BornOver o (born o))
    (P Q T : List (ℕ×ℕ×ℕ))
    (hHp : P.map Prod.fst=(ancestryAddresses c h).map born)
    (hQa : Q.map Prod.fst=(ancestryAddresses (follow c h) a).map born)
    (hTb : T.map Prod.fst=(ancestryAddresses (follow c h) b).map born)
    (hH : h.map (faceVerts ∘ Subtype.val)=P.map (fun x=>{x.1,x.2.1,x.2.2}))
    (hA : a.map (faceVerts ∘ Subtype.val)=Q.map (fun x=>{x.1,x.2.1,x.2.2}))
    (hB : b.map (faceVerts ∘ Subtype.val)=T.map (fun x=>{x.1,x.2.1,x.2.2}))
    (hD : degreeDagTriples U (P++Q++T))
    (hCA : degreeAncestryChain (degreeTripleParent (P++Q++T)) ((P++Q).map Prod.fst))
    (hCB : degreeAncestryChain (degreeTripleParent (P++Q++T)) ((P++T).map Prod.fst))
    (z y : ℕ) (hz : ((P++Q).map Prod.fst).getLast?=some z)
    (hy : y∈U ∧ P++T=[] ∨ ((P++T).map Prod.fst).getLast?=some y) :
    let j := min d P.length+(d-P.length-Q.length)
    let ps := P++Q++T
    let E := U∪((ps.take d).map Prod.fst).toFinset
    let B := degreeFrozenForkRoots c (h++a) (h++b) d j E z y
    let S := ps.drop d
    B.card≤10 ∧ B⊆E ∧ degreeDagTriples B S ∧
      z∈B.toList++S.map Prod.fst ∧ y∈B.toList++S.map Prod.fst ∧
      (∀ v∈S.map Prod.fst,∃ x,(x=z∨x=y) ∧ ReflTransGen (degreeTripleParent S) x v) := by
  classical
  dsimp only
  let j := min d P.length+(d-P.length-Q.length)
  let ps := P++Q++T
  let E := U∪((ps.take d).map Prod.fst).toFinset
  let S := ps.drop d
  let C := degreeFocusVertices (follow c ((h++a).take d))
  let D := degreeFocusVertices (follow c ((h++b).take j))
  let M := ({z,y}:Finset ℕ).filter (fun v=>v∈E)
  let B := C∪D∪M
  have hE : C∪D⊆E := degree_two_clipped_foci_are_early c h a b d U hU born hZ P Q T hHp hQa hTb
  have hBB : B⊆E := by
    intro x hx
    exact (mem_union.mp hx).elim (fun hh=>hE hh) (fun hh=>(mem_filter.mp hh).2)
  have hFresh (xs : List (ℕ×ℕ×ℕ)) (hIn : ∀ t∈xs,t∈ps)
      (hN : (xs.map Prod.fst).Nodup) : degreeFreshAlong U (xs.map Prod.fst) := by
    apply degree_fresh_from_nodup U _ hN
    intro x hx
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hx
    exact (degree_fresh_labels U _ (degree_dag_fresh U ps hD)).2 _ (List.mem_map.mpr ⟨q,hIn q hq,rfl⟩)
  have hNps := (degree_fresh_labels U _ (degree_dag_fresh U ps hD)).1
  have hNP : ((P++Q).map Prod.fst).Nodup := by
    exact (List.nodup_append.mp (by simpa [ps,List.map_append] using hNps :
      ((P++Q).map Prod.fst++T.map Prod.fst).Nodup)).1
  have hNT : ((P++T).map Prod.fst).Nodup := by
    have hh : P.map Prod.fst++Q.map Prod.fst++T.map Prod.fst=((P++Q++T).map Prod.fst) := by
      simp [List.map_append]
    apply List.Sublist.nodup _ hNps
    rw [←hh,List.map_append]
    simp only [List.append_assoc]
    exact (List.Sublist.refl _).append (List.sublist_append_right _ _)
  have hTP : (P++Q).map Prod.fst=(ancestryAddresses c (h++a)).map born := by
    rw [degree_ancestry_append,List.map_append,List.map_append,hHp,hQa]
  have hTT : (P++T).map Prod.fst=(ancestryAddresses c (h++b)).map born := by
    rw [degree_ancestry_append,List.map_append,List.map_append,hHp,hTb]
  have hFP := hFresh (P++Q) (fun _=>List.mem_append_left _) hNP
  have hFT := hFresh (P++T) (by
      intro q hq
      exact (List.mem_append.mp hq).elim
        (fun hh=>List.mem_append_left _ (List.mem_append_left _ hh))
        (fun hh=>List.mem_append_right _ hh)) hNT
  have hWP : (h++a).map (faceVerts ∘ Subtype.val)=(P++Q).map (fun x=>{x.1,x.2.1,x.2.2}) := by
    simp only [List.map_append,hH,hA]
  have hWT : (h++b).map (faceVerts ∘ Subtype.val)=(P++T).map (fun x=>{x.1,x.2.1,x.2.2}) := by
    simp only [List.map_append,hH,hB]
  obtain ⟨hC,hPC⟩:=degree_late_face_roster_for_drop hi c get fuel t (h++a) hL hReg U hU born
    (fun o ho=>hZ o (List.mem_append_left _ ho)) (hTP ▸ hFP) (P++Q) hTP hWP d
  obtain ⟨hD1,hTC⟩:=degree_late_face_roster_for_drop hi c get fuel t (h++b) hR hReg U hU born
    (fun o ho=>hZ o (List.mem_append_right _ ho)) (hTT ▸ hFT) (P++T) hTT hWT j
  have hCutA : (P++Q).drop d=P.drop d++Q.drop (d-P.length) := List.drop_append_eq_append_drop
  have hCutB : (P++T).drop j=P.drop d++T.drop (d-P.length-Q.length) :=
    degree_fork_drop_right P Q T d
  have hCut : S=(P++Q).drop d++T.drop (d-P.length-Q.length) := by
    change ((P++Q)++T).drop d=_
    rw [List.drop_append_eq_append_drop,List.length_append,Nat.sub_sub]
  have hLetter (v) (hv : v∈S) : v∈(P++Q).drop d ∨ v∈(P++T).drop j := by
    rw [hCut] at hv
    exact (List.mem_append.mp hv).imp id (fun hh=>hCutB.symm ▸ List.mem_append_right _ hh)
  have hAddC {x} (hx : x∈C∪(((P++Q).drop d).map Prod.fst).toFinset) : x∈B∪(S.map Prod.fst).toFinset := by
    rcases mem_union.mp hx with hh|hh
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hh))
    · apply mem_union_right
      rw [hCut,List.map_append,List.toFinset_append]
      exact mem_union_left _ hh
  have hAddD {x} (hx : x∈D∪(((P++T).drop j).map Prod.fst).toFinset) : x∈B∪(S.map Prod.fst).toFinset := by
    rcases mem_union.mp hx with hh|hh
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hh))
    · rw [hCutB,List.map_append,List.toFinset_append] at hh
      apply mem_union_right
      rw [hCut,hCutA,List.map_append,List.map_append,List.toFinset_append,List.toFinset_append]
      rcases mem_union.mp hh with hx|hx
      · exact mem_union_left _ (mem_union_left _ hx)
      · exact mem_union_right _ hx
  have hNo (x) (hx : x∈S.map Prod.fst) : x∉B := by
    intro hh
    rcases mem_union.mp (hBB hh) with hU'|hPre
    · apply (degree_fresh_labels U _ (degree_dag_fresh U ps hD)).2 x _ hU'
      rw [←List.take_append_drop d ps,List.map_append]
      exact List.mem_append_right _ hx
    · have hN' : (((ps.take d).map Prod.fst)++S.map Prod.fst).Nodup := by
        rw [←List.map_append,List.take_append_drop]
        exact hNps
      exact (List.nodup_append.mp hN').2.2 (List.mem_toFinset.mp hPre) hx
  have hDag := degree_dag_clip_change_boundary U B ps d hD hNo (by
    intro v hv
    rcases hLetter v hv with hh|hh
    · exact ⟨hAddC (hPC v hh (by simp)),hAddC (hPC v hh (by simp))⟩
    · exact ⟨hAddD (hTC v hh (by simp)),hAddD (hTC v hh (by simp))⟩)
  have hMarkAll (v : ℕ) (hv : v=z∨v=y) : v∈U ∨ v∈ps.map Prod.fst := by
    rcases hv with rfl|rfl
    · right
      rw [List.map_append]
      exact List.mem_append_left _ (List.mem_of_getLast? hz)
    · rcases hy with hh|hh
      · exact Or.inl hh.1
      · right
        have hMem := List.mem_of_getLast? hh
        simp only [ps,List.map_append,List.mem_append] at hMem ⊢
        tauto
  have hMark (v : ℕ) (hv : v=z∨v=y) : v∈B.toList++S.map Prod.fst := by
    have hm : v∈({z,y}:Finset ℕ) := by simpa using hv
    have hIn : v∈E ∨ v∈S.map Prod.fst := by
      rcases hMarkAll v hv with hh|hh
      · exact Or.inl (mem_union_left _ hh)
      · rw [←List.take_append_drop d ps,List.map_append,List.mem_append] at hh
        exact hh.imp (fun h=>mem_union_right _ (List.mem_toFinset.mpr h)) id
    exact List.mem_append.mpr (hIn.imp (fun h=>mem_toList.mpr (mem_union_right _ (mem_filter.mpr ⟨hm,h⟩))) id)
  have hSize : B.card≤10 := by
    have h1 : C.card≤4 := hC
    have h2 : D.card≤4 := hD1
    have h3 : M.card≤2 := (card_filter_le _ _).trans (by
      exact (card_insert_le _ _).trans (by simp))
    have h4 := card_union_le C D
    have h5 : B.card≤(C∪D).card+M.card := card_union_le (C∪D) M
    omega
  exact ⟨hSize,hBB,hDag,hMark z (Or.inl rfl),hMark y (Or.inr rfl),
    degree_clipped_fork_parent_reach P Q T d z y hNps hCA hCB hz (hy.imp And.right id)⟩

#print axioms degree_clipped_actual_fork_certificate
end
end JSP960.TerminalDegreeAdaptive
