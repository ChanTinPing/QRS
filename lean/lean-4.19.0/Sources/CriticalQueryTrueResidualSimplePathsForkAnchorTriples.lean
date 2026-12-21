module

public import CriticalQueryTrueResidualSimplePathsCausalAnchorTriples
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset TerminalInvariants RemovalProcess BookJointSurvival
open BookSingleSurvival Catalog Visits SeedAndAncestors ScaffoldClosure PriorCompetition PathLayout RareCover
open scoped Classical
noncomputable section
universe u
variable {Root : Type u} {g : Graph} {os : List Offer} {L : ℕ}

theorem p3_follow_focus_avoids_two_anchors
    (hi : ∀ T∈os,Eligible g T) (c : Call Root g os L) (get : Address Root g os L→ℝ)
    (fuel : ℕ) (t : ℝ) (p : List (OfferType os)) (hP : pathConditions get fuel c t p)
    (hReg : Regular (physicalCall c)) (anchors : Finset ℕ)
    (hAvoid : ∀ e∈(physicalCall c).focus,¬(e.1∈anchors ∧ e.2∈anchors))
    (born : Address Root g os L→ℕ)
    (hBirth : ∀ a∈ancestryAddresses c p,BornOver a (born a) ∧ born a∉anchors) :
    ∀ e∈(physicalCall (follow c p)).focus,¬(e.1∈anchors ∧ e.2∈anchors) := by
  induction p generalizing c fuel t with
  | nil => exact hAvoid
  | cons T ps ih =>
    cases fuel with
    | zero => exact hP.elim
    | succ j =>
      let o : Address Root g os L := (c,T)
      have ho : o∈catalog c := hP.1.1
      have hBorn := hBirth o List.mem_cons_self
      apply ih (nextCall o) j (get o) hP.2 (next_regular hi hReg ho) ?_
        (fun a ha=>hBirth a (List.mem_cons_of_mem _ ha))
      intro e he
      have ht := degree_next_focus_contains_birth hi ho hReg hBorn.1 e he
      rintro ⟨h₁,h₂⟩
      exact hBorn.2 (ht.elim (fun h=>h ▸ h₁) (fun h=>h ▸ h₂))

theorem p3_actual_fork_triples_one_anchor
    {R : Type*} {g : Graph} {os : List Offer} {L : ℕ}
    (hi : ∀ T∈os,Eligible g T) (c : Call R g os L)
    (get : Address R g os L→ℝ) (fuel : ℕ) (t : ℝ)
    (stem left right : List (OfferType os))
    (hL : pathConditions get fuel c t (stem++left))
    (hR : pathConditions get fuel c t (stem++right))
    (hReg : Regular (physicalCall c)) (U : Finset ℕ) (hU : focusInside c U)
    (anchors : Finset ℕ) (hAnch : anchors⊆U)
    (hAvoid : ∀ e∈(physicalCall c).focus,¬(e.1∈anchors ∧ e.2∈anchors))
    (born : Address R g os L→ℕ)
    (hZ : ∀ o∈ancestryAddresses c (stem++left)++ancestryAddresses c (stem++right),BornOver o (born o))
    (hBirthNot : ∀ o∈ancestryAddresses c stem,born o∉anchors)
    (hFresh : degreeFreshAlong U
      (((ancestryAddresses c stem).map born++ (ancestryAddresses (follow c stem) left).map born)++
            (ancestryAddresses (follow c stem) right).map born)) :
    ∃ h a b : List (ℕ×ℕ×ℕ),
      h.map Prod.fst=(ancestryAddresses c stem).map born ∧
      a.map Prod.fst=(ancestryAddresses (follow c stem) left).map born ∧
      b.map Prod.fst=(ancestryAddresses (follow c stem) right).map born ∧
      stem.map (faceVerts ∘ Subtype.val)=h.map (fun x=>{x.1,x.2.1,x.2.2}) ∧
      left.map (faceVerts ∘ Subtype.val)=a.map (fun x=>{x.1,x.2.1,x.2.2}) ∧
      right.map (faceVerts ∘ Subtype.val)=b.map (fun x=>{x.1,x.2.1,x.2.2}) ∧
      degreeDagTriples U (h++a++b) ∧
      (∀ w∈h++a++b,edge w.1 w.2.1∈g.toFinset ∧ edge w.1 w.2.2∈g.toFinset ∧ ¬(w.2.1∈anchors ∧ w.2.2∈anchors)) := by
  classical
  let d := follow c stem
  let xs := (ancestryAddresses c stem).map born
  let ys := (ancestryAddresses d left).map born
  let zs := (ancestryAddresses d right).map born
  let V := U ∪ xs.toFinset
  let W := V ∪ ys.toFinset
  have hPre := pathConditions_prefix get c fuel t stem left hL
  have hF' : degreeFreshAlong U (xs++ys++zs) := hFresh
  have hXP := degree_fresh_append_prefix U xs (ys++zs) (List.append_assoc xs ys zs ▸ hF')
  have hYP := degree_fresh_append_suffix U xs (ys++zs) (List.append_assoc xs ys zs ▸ hF')
  have hY := degree_fresh_append_prefix V ys zs hYP
  have hZ' := degree_fresh_append_suffix V ys zs hYP
  rw [degree_ancestry_append,degree_ancestry_append] at hZ
  have hStem (o) (ho : o∈ancestryAddresses c stem) : BornOver o (born o) :=
    hZ _ (List.mem_append_left _ (List.mem_append_left _ ho))
  have hLeft (o) (ho : o∈ancestryAddresses d left) : BornOver o (born o) :=
    hZ _ (List.mem_append_left _ (List.mem_append_right _ ho))
  have hRight (o) (ho : o∈ancestryAddresses d right) : BornOver o (born o) :=
    hZ _ (List.mem_append_right _ (List.mem_append_right _ ho))
  have hFd : focusInside d V := degree_follow_boundaries c stem U hU born hStem
  have hFw : focusInside d W := fun e he=>⟨mem_union_left _ (hFd e he).1,mem_union_left _ (hFd e he).2⟩
  have hRd : Regular (physicalCall d) := degree_regular_along_conditioned_path hi c stem fuel t get hReg hPre
  have hAd : ∀ e∈(physicalCall d).focus,¬(e.1∈anchors ∧ e.2∈anchors) :=
    p3_follow_focus_avoids_two_anchors hi c get fuel t stem hPre hReg anchors hAvoid born
      (fun o ho=>⟨hStem o ho,hBirthNot o ho⟩)
  have hAV : anchors⊆V := fun _ h=>mem_union_left _ (hAnch h)
  have hAW : anchors⊆W := fun _ h=>mem_union_left _ (hAV h)
  obtain ⟨tL,hPL⟩ := degree_ancestry_suffix_legal get c fuel t stem left hL
  obtain ⟨tR,hPR⟩ := degree_ancestry_suffix_legal get c fuel t stem right hR
  obtain ⟨eh,hh,hAh⟩:=path_parent_chart_one_anchor hi c get fuel t stem hPre hReg U none hU anchors hAnch hAvoid
    (by simp) born hStem hXP
  obtain ⟨ea,ha,hAa⟩:=path_parent_chart_one_anchor hi d get (fuel-stem.length) tL left hPL hRd V none hFd anchors hAV hAd
    (by simp) born hLeft hY
  obtain ⟨eb,hb,hAb⟩:=path_parent_chart_one_anchor hi d get (fuel-stem.length) tR right hPR hRd W none hFw anchors hAW hAd
    (by simp) born hRight hZ'
  obtain ⟨h,_,hx,hHw,hHc,hHe⟩:=path_parent_chart_causal_triples g U none xs eh _ hh anchors hAh
  obtain ⟨a,_,hy,hAw,hAc,hAe⟩:=path_parent_chart_causal_triples g V none ys ea _ ha anchors hAa
  obtain ⟨b,_,hz,hBw,hBc,hBe⟩:=path_parent_chart_causal_triples g W none zs eb _ hb anchors hAb
  refine ⟨h,a,b,hx,hy,hz,by simpa only [List.map_map] using hHw,
    by simpa only [List.map_map] using hAw,by simpa only [List.map_map] using hBw,?_,?_⟩
  · have ha' := degree_dag_of_causal V none a hAc
    have hb' := degree_dag_of_causal W none b hBc
    have hh' := degree_dag_of_causal U none h hHc
    have hUV : U∪(h.map Prod.fst).toFinset=V := by rw [hx]
    have hVY : U∪((h++a).map Prod.fst).toFinset=W := by
      simp [W,V,hx,hy,union_assoc]
    apply degree_dag_append U (h++a) b
    · exact degree_dag_append U h a hh' (hUV.symm ▸ ha')
    · exact hVY.symm ▸ hb'
  · intro w hw
    rcases List.mem_append.mp hw with h|h
    · rcases List.mem_append.mp h with h|h
      · exact (hHe _ h).2.2
      · exact (hAe _ h).2.2
    · exact (hBe _ h).2.2

end
end JSP960.TerminalDegreeAdaptive.ManySpines

