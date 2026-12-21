module

public import TerminalDegreeActualLateForkCertificate
@[expose] public section

/-! No late mark needs to be chosen as a root after the hidden word
completes. An early mark is either a seed endpoint or is the last
birth of an already completed arm. It is then present in that arm's
frozen current focus. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset Relation JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival Catalog Visits PriorCompetition ScaffoldClosure SeedAndAncestors PathLayout
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {R : Type*} {g : Graph} {os : List Offer} {L : ℕ}

theorem degree_last_of_nonempty_drop_mem {α : Type*} (xs : List α) (k : ℕ) (x : α)
    (h : xs.getLast?=some x) (hk : k<xs.length) : x∈xs.drop k := by
  have hh : xs.drop k≠[] := by
    intro he
    have h0 := congrArg List.length he
    simp at h0
    omega
  have h' : (xs.drop k).getLast?=some x := by
    have he := congrArg List.getLast? (List.take_append_drop k xs)
    rw [List.getLast?_append,h] at he
    cases hLast : (xs.drop k).getLast? with
    | none => exact (hh (List.getLast?_eq_none_iff.mp hLast)).elim
    | some y => simpa [hLast] using he
  exact List.mem_of_getLast? h'

theorem degree_left_mark_cut_complete
    (P Q T : List (ℕ×ℕ×ℕ)) (d z : ℕ)
    (hN : ((P++Q++T).map Prod.fst).Nodup)
    (hz : ((P++Q).map Prod.fst).getLast?=some z)
    (hEarly : z∈(((P++Q++T).take d).map Prod.fst)) : P.length+Q.length≤d := by
  by_contra! h
  have hM := degree_last_of_nonempty_drop_mem ((P++Q).map Prod.fst) d z hz (by simpa using h)
  have hm : z∈((P++Q++T).drop d).map Prod.fst := by
    rw [List.map_drop] at *
    rw [List.map_append,List.drop_append_eq_append_drop]
    exact List.mem_append_left _ hM
  have hh : ((((P++Q++T).take d).map Prod.fst)++(((P++Q++T).drop d).map Prod.fst)).Nodup := by
    rwa [←List.map_append,List.take_append_drop]
  exact (List.nodup_append.mp hh).2.2 hEarly hm

theorem degree_right_mark_cut_complete
    (P Q T : List (ℕ×ℕ×ℕ)) (d y : ℕ)
    (hN : ((P++Q++T).map Prod.fst).Nodup)
    (hy : ((P++T).map Prod.fst).getLast?=some y)
    (hEarly : y∈(((P++Q++T).take d).map Prod.fst)) :
    P.length+T.length≤min d P.length+(d-P.length-Q.length) := by
  let j := min d P.length+(d-P.length-Q.length)
  change P.length+T.length≤j
  by_contra! h
  have hM := degree_last_of_nonempty_drop_mem ((P++T).map Prod.fst) j y hy (by simpa using h)
  rw [←List.map_drop,degree_fork_drop_right,List.map_append] at hM
  have hm : y∈((P++Q++T).drop d).map Prod.fst := by
    rcases List.mem_append.mp hM with hu|hu
    · rw [List.drop_append_eq_append_drop,List.drop_append_eq_append_drop,List.map_append,List.map_append]
      exact List.mem_append_left _ (List.mem_append_left _ hu)
    · rw [List.drop_append_eq_append_drop,List.length_append,←Nat.sub_sub,List.map_append]
      exact List.mem_append_right _ hu
  have hh : ((((P++Q++T).take d).map Prod.fst)++(((P++Q++T).drop d).map Prod.fst)).Nodup := by
    rwa [←List.map_append,List.take_append_drop]
  exact (List.nodup_append.mp hh).2.2 hEarly hm

theorem degree_finished_mark_in_focus
    (hi : ∀ T∈os,Eligible g T) (c : Call R g os L)
    (get : Address R g os L→ℝ) (fuel : ℕ) (t : ℝ)
    (p : List (OfferType os)) (hP : pathConditions get fuel c t p) (hr : Regular (physicalCall c))
    (born : Address R g os L→ℕ) (hB : ∀ o∈ancestryAddresses c p,BornOver o (born o))
    (z : ℕ) (hz : ((ancestryAddresses c p).map born).getLast?=some z)
    (d : ℕ) (hd : p.length≤d) : z∈degreeFocusVertices (follow c (p.take d)) := by
  classical
  rw [List.take_of_length_le hd]
  have hReg := degree_regular_along_conditioned_path hi c p fuel t get hr hP
  have hNE : (physicalCall (follow c p)).focus.Nonempty := by
    apply card_pos.mp
    rcases hReg with ⟨_,h₁⟩|⟨_,_,_,h₁⟩ <;> omega
  obtain ⟨e,he⟩:=hNE
  have hZ := degree_follow_focus_last_birth hi c get fuel t p hP hr born hB e he z hz
  exact mem_biUnion.mpr ⟨e,he,by simpa [eq_comm] using hZ⟩

theorem degree_dag_enlarge_roots (U V : Finset ℕ) (ts : List (ℕ×ℕ×ℕ))
    (h : degreeDagTriples U ts) (hUV : U⊆V)
    (hV : ∀ x∈ts.map Prod.fst,x∉V) : degreeDagTriples V ts := by
  induction ts generalizing U V with
  | nil => trivial
  | cons a as ih =>
    have hNo : ∀ x∈as.map Prod.fst,x∉insert a.1 V := by
      intro x hx hh
      rcases mem_insert.mp hh with rfl|hh
      · exact (List.nodup_cons.mp (degree_fresh_labels U _ (degree_dag_fresh U _ h)).1).1 hx
      · exact hV _ (List.mem_cons_of_mem _ hx) hh
    exact ⟨⟨hUV h.1.1,hUV h.1.2.1,hV _ (by simp),h.1.2.2.2⟩,
      ih (insert a.1 U) (insert a.1 V) h.2 (insert_subset_insert _ hUV) hNo⟩

theorem degree_clipped_actual_fork_fixed_pins
    (hi : ∀ T∈os,Eligible g T) (c : Call R g os L)
    (get : Address R g os L→ℝ) (fuel : ℕ) (t : ℝ)
    (h a b : List (OfferType os)) (d : ℕ)
    (hL : pathConditions get fuel c t (h++a))
    (hR : pathConditions get fuel c t (h++b))
    (hReg : Regular (physicalCall c)) (U : Finset ℕ) (hU : focusInside c U) (hSize : U.card≤2)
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
    let j := min d h.length+(d-h.length-a.length)
    let ps := P++Q++T
    let B := degreeFocusVertices (follow c ((h++a).take d)) ∪
      degreeFocusVertices (follow c ((h++b).take j)) ∪ U
    let S := ps.drop d
    B.card≤10 ∧ B⊆U∪((ps.take d).map Prod.fst).toFinset ∧ degreeDagTriples B S ∧
      z∈B.toList++S.map Prod.fst ∧ y∈B.toList++S.map Prod.fst ∧
      (∀ v∈S.map Prod.fst,∃ x,(x=z∨x=y) ∧ ReflTransGen (degreeTripleParent S) x v) := by
  classical
  dsimp only
  have hp := congrArg List.length hHp
  have hq := congrArg List.length hQa
  have ht := congrArg List.length hTb
  simp only [List.length_map,ancestry_length] at hp hq ht
  rw [←hp,←hq]
  let j := min d P.length+(d-P.length-Q.length)
  let ps := P++Q++T
  let E := U∪((ps.take d).map Prod.fst).toFinset
  let S := ps.drop d
  let C := degreeFocusVertices (follow c ((h++a).take d))
  let D := degreeFocusVertices (follow c ((h++b).take j))
  let B := C∪D∪U
  let M := degreeFrozenForkRoots c (h++a) (h++b) d j E z y
  obtain ⟨_,_,hm,hzM,hyM,hReach⟩:=degree_clipped_actual_fork_certificate
    hi c get fuel t h a b d hL hR hReg U hU born hZ P Q T hHp hQa hTb hH hA hB hD hCA hCB z y hz hy
  have hN := (degree_fresh_labels U _ (degree_dag_fresh U ps hD)).1
  have hN' : ∀ v∈S.map Prod.fst,v∉E := by
    intro w hw hE
    rcases mem_union.mp hE with h0|h1
    · apply (degree_fresh_labels U _ (degree_dag_fresh U ps hD)).2 w _ h0
      rw [←List.take_append_drop d ps,List.map_append]
      exact List.mem_append_right _ hw
    · have hh : ((((ps.take d).map Prod.fst)++S.map Prod.fst)).Nodup := by
        rw [←List.map_append,List.take_append_drop]
        exact hN
      exact (List.nodup_append.mp hh).2.2 (List.mem_toFinset.mp h1) hw
  have hTP : (P++Q).map Prod.fst=(ancestryAddresses c (h++a)).map born := by
    rw [degree_ancestry_append,List.map_append,List.map_append,hHp,hQa]
  have hTT : (P++T).map Prod.fst=(ancestryAddresses c (h++b)).map born := by
    rw [degree_ancestry_append,List.map_append,List.map_append,hHp,hTb]
  have hBE : B⊆E := by
    intro v hv
    rcases mem_union.mp hv with hv|hv
    · exact degree_two_clipped_foci_are_early c h a b d U hU born hZ P Q T hHp hQa hTb hv
    · exact mem_union_left _ hv
  have hBM : M⊆B := by
    intro v hv
    rcases mem_union.mp hv with hv|hv
    · exact mem_union_left _ hv
    · obtain ⟨hv,hvE⟩:=mem_filter.mp hv
      rcases mem_union.mp hvE with hU'|hEarly
      · exact mem_union_right _ hU'
      rcases (show v=z∨v=y from by simpa using hv) with hvz|hvy
      · subst v
        have hd := degree_left_mark_cut_complete P Q T d z hN hz (List.mem_toFinset.mp hEarly)
        apply mem_union_left
        apply mem_union_left
        exact degree_finished_mark_in_focus hi c get fuel t (h++a) hL hReg born
          (fun o ho=>hZ o (List.mem_append_left _ ho)) z (hTP ▸ hz) d (by simpa [←hp,←hq] using hd)
      · subst v
        rcases hy with hy|hy
        · exact mem_union_right _ hy.1
        have hd := degree_right_mark_cut_complete P Q T d y hN hy (List.mem_toFinset.mp hEarly)
        apply mem_union_left
        apply mem_union_right
        exact degree_finished_mark_in_focus hi c get fuel t (h++b) hR hReg born
          (fun o ho=>hZ o (List.mem_append_right _ ho)) y (hTT ▸ hy) j (by simpa [←hp,←ht] using hd)
  have hDag : degreeDagTriples B S :=
    degree_dag_enlarge_roots M B S hm hBM (fun v hv hv' => hN' v hv (hBE hv'))
  have hCard : B.card≤10 := by
    have cutReg (p : List (OfferType os)) (hP : pathConditions get fuel c t p) (k : ℕ) :
        Regular (physicalCall (follow c (p.take k))) := by
      apply degree_regular_along_conditioned_path hi c _ fuel t get hReg
      apply RareCover.pathConditions_prefix get c fuel t _ (p.drop k)
      simpa only [List.take_append_drop] using hP
    have hC := degree_focus_vertices_at_most_four _ (cutReg (h++a) hL d)
    have hD' := degree_focus_vertices_at_most_four _ (cutReg (h++b) hR j)
    have hab := card_union_le C D
    have hAB := card_union_le (C∪D) U
    change C.card≤4 at hC
    change D.card≤4 at hD'
    change (C∪D∪U).card≤10
    omega
  refine ⟨hCard,hBE,hDag,?_,?_,hReach⟩
  · exact List.mem_append.mpr ((List.mem_append.mp hzM).imp
      (fun h=>mem_toList.mpr (hBM (mem_toList.mp h))) id)
  · exact List.mem_append.mpr ((List.mem_append.mp hyM).imp
      (fun h=>mem_toList.mpr (hBM (mem_toList.mp h))) id)

#print axioms degree_clipped_actual_fork_fixed_pins
end
end JSP960.TerminalDegreeAdaptive
