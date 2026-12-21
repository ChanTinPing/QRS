module

public import TerminalDegreeActualShortMarkCount
@[expose] public section

/-! Joining the common stem and the two separate arms of the real
single-root defect. The total order stem,left,right is topological; it
does not invent a predecessor relation across the fork. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival Catalog Visits PriorCompetition ScaffoldClosure SeedAndAncestors PathLayout RareCover
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def degreeDagTriples (U : Finset ℕ) : List (ℕ×ℕ×ℕ)→Prop
  | []=>True
  | (z,a,b)::ts=> (a∈U ∧ b∈U ∧ z∉U ∧ a≠b) ∧ degreeDagTriples (insert z U) ts

theorem degree_dag_of_causal (U : Finset ℕ) (last : Option ℕ)
    (ts : List (ℕ×ℕ×ℕ)) (h : degreeCausalTriples U last ts) :
    degreeDagTriples U ts := by
  induction ts generalizing U last with
  | nil => trivial
  | cons a as ih => exact ⟨⟨h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2.1⟩,ih _ _ h.2⟩

theorem degree_dag_append (U : Finset ℕ) (ts vs : List (ℕ×ℕ×ℕ))
    (h : degreeDagTriples U ts)
    (h' : degreeDagTriples (U∪(ts.map Prod.fst).toFinset) vs) :
    degreeDagTriples U (ts++vs) := by
  classical
  induction ts generalizing U with
  | nil => simpa using h'
  | cons a as ih =>
    refine ⟨h.1,ih (insert a.1 U) h.2 ?_⟩
    have hEq : insert a.1 U ∪ (as.map Prod.fst).toFinset =
        U ∪ ((a::as).map Prod.fst).toFinset := by
      ext x
      simp only [mem_union,mem_insert,List.map_cons,List.toFinset_cons]
      tauto
    rwa [hEq]

theorem degree_fresh_append_prefix (U : Finset ℕ) (a b : List ℕ)
    (h : degreeFreshAlong U (a++b)) : degreeFreshAlong U a := by
  induction a generalizing U with
  | nil => trivial
  | cons z zs ih => exact ⟨h.1,ih _ h.2⟩

theorem degree_ancestry_actual_fork_triples
    {R : Type*} {g : Graph} {os : List Offer} {L : ℕ}
    (hi : ∀ T∈os,Eligible g T) (c : Call R g os L)
    (get : Address R g os L→ℝ) (fuel : ℕ) (t : ℝ)
    (stem left right : List (OfferType os))
    (hL : pathConditions get fuel c t (stem++left))
    (hR : pathConditions get fuel c t (stem++right))
    (hReg : Regular (physicalCall c)) (U : Finset ℕ) (hU : focusInside c U)
    (born : Address R g os L→ℕ)
    (hZ : ∀ o∈ancestryAddresses c (stem++left)++ancestryAddresses c (stem++right),BornOver o (born o))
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
      (∀ w∈h++a++b,edge w.1 w.2.1∈g.toFinset ∧ edge w.1 w.2.2∈g.toFinset) := by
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
  obtain ⟨tL,hPL⟩ := degree_ancestry_suffix_legal get c fuel t stem left hL
  obtain ⟨tR,hPR⟩ := degree_ancestry_suffix_legal get c fuel t stem right hR
  obtain ⟨eh,hh⟩:=degree_actual_ancestry_parent_chart hi c get fuel t stem hPre hReg U none hU
    (by simp) born hStem hXP
  obtain ⟨ea,ha⟩:=degree_actual_ancestry_parent_chart hi d get (fuel-stem.length) tL left hPL hRd V none hFd
    (by simp) born hLeft hY
  obtain ⟨eb,hb⟩:=degree_actual_ancestry_parent_chart hi d get (fuel-stem.length) tR right hPR hRd W none hFw
    (by simp) born hRight hZ'
  obtain ⟨h,_,hx,hHw,hHc,hHe⟩:=degree_parent_chart_causal_triples g U none xs eh _ hh
  obtain ⟨a,_,hy,hAw,hAc,hAe⟩:=degree_parent_chart_causal_triples g V none ys ea _ ha
  obtain ⟨b,_,hz,hBw,hBc,hBe⟩:=degree_parent_chart_causal_triples g W none zs eb _ hb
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

#print axioms degree_ancestry_actual_fork_triples
end
end JSP960.TerminalDegreeAdaptive
