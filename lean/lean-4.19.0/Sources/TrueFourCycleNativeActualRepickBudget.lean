module

public import TrueFourCycleNativeRepickIntervalBudget
@[expose] public section

/-! Re-pick actual consecutive routes. Each route loses its final
unpayable incoming port, and at most two additional ordinal seams
per job discard collisions. Every retained mark is assigned a
specific real predecessor occurrence and all retained pairs have
disjoint physical ports. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped List BigOperators
noncomputable section
variable {L : ℕ}

theorem consecutive_cone_droplast_is_interval (dir : Bool) (xs : List (Fin L))
    (hChain : xs.IsChain (fun i j=>if dir then j.val=i.val+1 else i.val=j.val+1)) :
    ∃ lo hi : ℕ, ∀ i : Fin L,i∈xs.dropLast ↔ lo ≤ i.val ∧ i.val ≤ hi := by
  classical
  cases xs with
  | nil =>
    exact ⟨1,0,by intro i; simp; omega⟩
  | cons a as =>
    cases ham : as.length with
    | zero =>
      have he : as=[] := List.length_eq_zero_iff.mp ham
      exact ⟨1,0,by intro i; simp [he]; omega⟩
    | succ m =>
      let len := as.length
      have hLen : 0<len := by dsimp [len]; omega
      have hGet (j : ℕ) (hj : j<len) :
          ((a::as).dropLast[j]'(by rw [List.length_dropLast,List.length_cons]; exact hj)).val =
          ((a::as)[j]'(by simp only [List.length_cons]; dsimp [len] at hj; omega)).val := by
        simp only [List.dropLast_eq_take,List.getElem_take]
      have hDP : (a::as).dropLast.length=len := by simp [len]
      cases dir
      · have hCh : (a::as).IsChain (fun i j=>i.val=j.val+1) := by simpa using hChain
        have idx (j : ℕ) (hj : j<(a::as).length) : (a::as)[j].val+j=a.val := by
          cases j with
          | zero => simp
          | succ k =>
            have hp := descending_cone_route_index a as hCh k (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hj)
            simpa only [List.getElem_cons_succ,Nat.succ_eq_add_one,Nat.add_assoc] using hp
        have hLast : len-1<(a::as).length := by simp only [List.length_cons]; dsimp [len]; omega
        let lower := (a::as)[len-1].val
        have hLower : lower+(len-1)=a.val := idx (len-1) hLast
        refine ⟨lower,a.val,?_⟩
        intro i
        constructor
        · intro hi
          obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hi
          have hj' : j<len := by rwa [←hDP]
          have he' := (congrArg Fin.val he).symm.trans (hGet j hj')
          have hI := idx j (by simp only [List.length_cons]; dsimp [len] at hj'; omega)
          omega
        · rintro ⟨h₁,h₂⟩
          let j := a.val-i.val
          have hj : j<len := by dsimp [j]; omega
          apply List.mem_iff_getElem.mpr
          refine ⟨j,(hDP ▸ hj),Fin.ext ?_⟩
          rw [hGet j hj]
          have hI := idx j (by simp only [List.length_cons]; dsimp [len] at hj; omega)
          have hJ : j=a.val-i.val := rfl
          omega
      · have hCh : (a::as).IsChain (fun i j=>j.val=i.val+1) := by simpa using hChain
        have idx (j : ℕ) (hj : j<(a::as).length) : (a::as)[j].val=a.val+j := by
          cases j with
          | zero => simp
          | succ k =>
            have hp := ascending_cone_route_index a as hCh k (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hj)
            simpa only [List.getElem_cons_succ,Nat.succ_eq_add_one,Nat.add_assoc] using hp
        refine ⟨a.val,a.val+len-1,?_⟩
        intro i
        constructor
        · intro hi
          obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hi
          have hj' : j<len := by rwa [←hDP]
          have he' := (congrArg Fin.val he).symm.trans (hGet j hj')
          have hI := idx j (by simp only [List.length_cons]; dsimp [len] at hj'; omega)
          omega
        · rintro ⟨h₁,h₂⟩
          let j := i.val-a.val
          have hj : j<len := by dsimp [j]; omega
          apply List.mem_iff_getElem.mpr
          refine ⟨j,(hDP ▸ hj),Fin.ext ?_⟩
          rw [hGet j hj]
          have hI := idx j (by simp only [List.length_cons]; dsimp [len] at hj; omega)
          have hJ : j = _ := (show j = _ from rfl)
          omega

theorem actual_cone_incoming_repick_at_most_three_per_job
    {J : Type*} [Fintype J] [LinearOrder J]
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (dir : J→Bool) (jobs : J→List (Fin L))
    (hRoute : ∀ j,(jobs j).IsChain (fun a b=>if dir j then b.val=a.val+1 else a.val=b.val+1)) :
    let allGates := Finset.univ.biUnion (fun j=>(jobs j).toFinset)
    ∃ (S : Finset (Fin L)) (pick : S→J),
      (allGates\S).card≤3*Fintype.card J ∧
      (∀ i : S,i.val∈(jobs (pick i)).dropLast) ∧
      (∀ a b : S,a≠b →
        Disjoint (coneIncomingCharge v vs (dir (pick a)) a.val)
          (coneIncomingCharge v vs (dir (pick b)) b.val)) := by
  classical
  intro allGates
  choose lo hi hh using (fun j=>consecutive_cone_droplast_is_interval (dir j) (jobs j) (hRoute j))
  let avail := Finset.univ.biUnion (fun j=>(jobs j).dropLast.toFinset)
  let role := canonicalRepickDir (L:=L) lo hi dir
  let S := avail\coneSeamDrop avail role
  have hCovered (i : Fin L) (hi' : i∈avail) : (activeRepickJobs lo hi i).Nonempty := by
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hi'
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hh j i).mp (List.mem_toFinset.mp hj)⟩⟩
  let pick (i : S) := canonicalRepickJob lo hi i.val (hCovered i.val (Finset.mem_sdiff.mp i.property).1)
  have hPick (i : S) : i.val∈(jobs (pick i)).dropLast :=
    (hh (pick i) i.val).mpr (Finset.mem_filter.mp (canonicalRepickJob_mem lo hi i.val
      (hCovered i.val (Finset.mem_sdiff.mp i.property).1))).2
  have hRole (i : S) : role i.val=dir (pick i) := by
    unfold role canonicalRepickDir
    rw [dite_eq_left (hCovered i.val (Finset.mem_sdiff.mp i.property).1)]
  refine ⟨S,pick,?_,hPick,?_⟩
  · have hDrop : (allGates\avail).card≤Fintype.card J := reachable_gates_missing_incoming_card_le jobs
    have hSeams : (coneSeamDrop avail role).card≤2*Fintype.card J :=
      canonical_repicked_seams_card_le lo hi dir avail hCovered
    have hsub : allGates\S⊆(allGates\avail)∪coneSeamDrop avail role := by
      intro i hi'
      obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp hi'
      by_cases hh : i∈avail
      · exact Finset.mem_union_right _ (Classical.byContradiction (fun h=>hn (Finset.mem_sdiff.mpr ⟨hh,h⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha,hh⟩)
    have hb := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  · intro a b hab
    rw [←hRole a,←hRole b]
    exact retained_cone_incoming_charges_pairwise_disjoint v vs hv avail role a.property b.property
      (fun h=>hab (Subtype.ext h))

end
end JSP960.TrueFourCycle

