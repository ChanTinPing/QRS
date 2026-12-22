module

public import TrueFourCycleNativeConeOldNewBudget
@[expose] public section

/-! Inward repicking can create a second kind of seam: two distinct
and disjoint paid ports may point to the same named gate. This is
not absorbed by resource disjointness. Remove one direction-turn
endpoint at ordinal distance two; the loss is at most four/job. -/
namespace JSP960.TrueFourCycle
open scoped BigOperators
noncomputable section
variable {L : ℕ} {J : Type*} [Fintype J] [LinearOrder J]

def coneIncomingMarkIndex (d : Bool) (i : Fin L) : ℤ :=
  if d then (i.val : ℤ)+1 else (i.val : ℤ)-1

theorem same_incoming_mark_index_only_at_two_step_turn
    (d : Fin L→Bool) (a b : Fin L) (hab : a.val<b.val)
    (h : coneIncomingMarkIndex (d a) a=coneIncomingMarkIndex (d b) b) :
    d a=true ∧ d b=false ∧ b.val=a.val+2 := by
  cases ha : d a <;> cases hb : d b <;>
    simp [coneIncomingMarkIndex,ha,hb] at h ⊢ <;> omega

def coneSharedMarkDrop (S : Finset (Fin L)) (d : Fin L→Bool) : Finset (Fin L) := by
  classical
  exact S.filter (fun b=>∃ a∈S,d a=true ∧ d b=false ∧ b.val=a.val+2)

theorem incoming_mark_indices_injective_after_shared_mark_drop
    (S : Finset (Fin L)) (d : Fin L→Bool) :
    ∀ a∈S\coneSharedMarkDrop S d,∀ b∈S\coneSharedMarkDrop S d,
      coneIncomingMarkIndex (d a) a=coneIncomingMarkIndex (d b) b → a=b := by
  classical
  intro a ha b hb he
  rcases lt_trichotomy a.val b.val with h|h|h
  · have hX := same_incoming_mark_index_only_at_two_step_turn d a b h he
    exact ((Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp hb).1,a,(Finset.mem_sdiff.mp ha).1,hX⟩)).elim
  · exact Fin.ext h
  · have hX := same_incoming_mark_index_only_at_two_step_turn d b a h he.symm
    exact ((Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp ha).1,b,(Finset.mem_sdiff.mp hb).1,hX⟩)).elim

theorem two_apart_repicked_jobs_differ_near_endpoint
    (lo hi : J→ℕ) {a b : Fin L}
    (ha : (activeRepickJobs lo hi a).Nonempty) (hb : (activeRepickJobs lo hi b).Nonempty)
    (hAB : b.val=a.val+2)
    (hDiff : canonicalRepickJob lo hi a ha ≠ canonicalRepickJob lo hi b hb) :
    b.val=hi (canonicalRepickJob lo hi a ha)+1 ∨ b.val=hi (canonicalRepickJob lo hi a ha)+2 ∨
    b.val=lo (canonicalRepickJob lo hi b hb) ∨ b.val=lo (canonicalRepickJob lo hi b hb)+1 := by
  let A := canonicalRepickJob lo hi a ha
  let B := canonicalRepickJob lo hi b hb
  change b.val=hi A+1 ∨ b.val=hi A+2 ∨ b.val=lo B ∨ b.val=lo B+1
  have hA : lo A ≤ a.val ∧ a.val ≤ hi A := by
    simpa [activeRepickJobs,A] using canonicalRepickJob_mem lo hi a ha
  have hB : lo B ≤ b.val ∧ b.val ≤ hi B := by
    simpa [activeRepickJobs,B] using canonicalRepickJob_mem lo hi b hb
  by_cases h₁ : A∈activeRepickJobs lo hi b
  · by_cases h₂ : B∈activeRepickJobs lo hi a
    · have he : A=B := le_antisymm (Finset.min'_le _ _ h₂) (Finset.min'_le _ _ h₁)
      exact (hDiff he).elim
    · have h₂' : ¬(lo B ≤ a.val ∧ a.val ≤ hi B) := by simpa [activeRepickJobs] using h₂
      omega
  · have h₁' : ¬(lo A ≤ b.val ∧ b.val ≤ hi A) := by simpa [activeRepickJobs] using h₁
    omega

theorem canonical_repicked_shared_marks_card_le
    (lo hi : J→ℕ) (dir : J→Bool) (S : Finset (Fin L))
    (hCovered : ∀ i∈S,(activeRepickJobs lo hi i).Nonempty) :
    (coneSharedMarkDrop S (canonicalRepickDir lo hi dir)).card≤4*Fintype.card J := by
  classical
  let ends := Finset.univ.biUnion (fun j=>({lo j,lo j+1,hi j+1,hi j+2} : Finset ℕ))
  have hSub : (coneSharedMarkDrop S (canonicalRepickDir lo hi dir)).map
      ⟨Fin.val,Fin.val_injective⟩⊆ends := by
    intro n hn
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hn
    obtain ⟨hbS,a,haS,hdA,hdB,hAB⟩ := Finset.mem_filter.mp hb
    have ha := hCovered a haS
    have hb := hCovered b hbS
    have hNe : canonicalRepickJob lo hi a ha≠canonicalRepickJob lo hi b hb := by
      intro he
      simp only [canonicalRepickDir,dite_eq_left ha,dite_eq_left hb] at hdA hdB
      rw [he,hdB] at hdA
      cases hdA
    rcases two_apart_repicked_jobs_differ_near_endpoint lo hi ha hb hAB hNe with h|h|h|h
    · exact Finset.mem_biUnion.mpr ⟨canonicalRepickJob lo hi a ha,Finset.mem_univ _,by simp [h]⟩
    · exact Finset.mem_biUnion.mpr ⟨canonicalRepickJob lo hi a ha,Finset.mem_univ _,by simp [h]⟩
    · exact Finset.mem_biUnion.mpr ⟨canonicalRepickJob lo hi b hb,Finset.mem_univ _,by simp [h]⟩
    · exact Finset.mem_biUnion.mpr ⟨canonicalRepickJob lo hi b hb,Finset.mem_univ _,by simp [h]⟩
  have hCard (j : J) : ({lo j,lo j+1,hi j+1,hi j+2} : Finset ℕ).card≤4 := by
    have h₃ := Finset.card_insert_le (lo j+1) ({hi j+1,hi j+2} : Finset ℕ)
    have h₄ := Finset.card_insert_le (lo j) ({lo j+1,hi j+1,hi j+2} : Finset ℕ)
    have h₂ : ({hi j+1,hi j+2} : Finset ℕ).card≤2 := Finset.card_le_two
    omega
  have hEnd : ends.card≤4*Fintype.card J :=
    Finset.card_biUnion_le.trans (by simpa [mul_comm] using Finset.sum_le_sum (s:=Finset.univ) (fun j _=>hCard j))
  have h := (Finset.card_le_card hSub).trans hEnd
  rwa [Finset.card_map] at h

theorem actual_cone_repick_has_distinct_ports_and_clock_types
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (dir : J→Bool) (jobs : J→List (Fin L))
    (hRoute : ∀ j,(jobs j).IsChain (fun a b=>if dir j then b.val=a.val+1 else a.val=b.val+1)) :
    let W := Finset.univ.biUnion (fun j=>(jobs j).toFinset)
    ∃ (old : Finset (Fin L)) (pick : old→J),
      old⊆W ∧ (W\old).card≤7*Fintype.card J ∧
      (∀ i : old,i.val∈(jobs (pick i)).dropLast) ∧
      (∀ a b : old,a≠b → Disjoint (coneIncomingCharge v vs (dir (pick a)) a.val)
        (coneIncomingCharge v vs (dir (pick b)) b.val)) ∧
      Function.Injective (fun i : old=>coneIncomingMarkIndex (dir (pick i)) i.val) := by
  classical
  intro W
  choose lo hi hh using (fun j=>consecutive_cone_droplast_is_interval (dir j) (jobs j) (hRoute j))
  let avail := Finset.univ.biUnion (fun j=>(jobs j).dropLast.toFinset)
  let role := canonicalRepickDir (L:=L) lo hi dir
  let drop := coneSeamDrop avail role ∪ coneSharedMarkDrop avail role
  let S := avail\drop
  have hCov (i : Fin L) (hi' : i∈avail) : (activeRepickJobs lo hi i).Nonempty := by
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hi'
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hh j i).mp (List.mem_toFinset.mp hj)⟩⟩
  let pick (i : S) := canonicalRepickJob lo hi i.val (hCov _ (Finset.mem_sdiff.mp i.property).1)
  have hPick (i : S) : i.val∈(jobs (pick i)).dropLast :=
    (hh (pick i) i.val).mpr (Finset.mem_filter.mp (canonicalRepickJob_mem lo hi i.val
      (hCov _ (Finset.mem_sdiff.mp i.property).1))).2
  have hRole (i : S) : role i.val=dir (pick i) := by
    unfold role canonicalRepickDir
    rw [dite_eq_left (hCov _ (Finset.mem_sdiff.mp i.property).1)]
  have hSub : S⊆W := by
    intro i hi
    let w : S := ⟨i,hi⟩
    exact Finset.mem_biUnion.mpr ⟨pick w,Finset.mem_univ _,
      List.mem_toFinset.mpr ((List.dropLast_sublist (jobs (pick w))).subset (hPick w))⟩
  have hLoss : (W\S).card≤7*Fintype.card J := by
    have hD : (W\avail).card≤Fintype.card J := reachable_gates_missing_incoming_card_le jobs
    have hS : (coneSeamDrop avail role).card≤2*Fintype.card J := canonical_repicked_seams_card_le lo hi dir avail hCov
    have hM : (coneSharedMarkDrop avail role).card≤4*Fintype.card J := canonical_repicked_shared_marks_card_le lo hi dir avail hCov
    have hSub : W\S⊆(W\avail)∪drop := by
      intro i hi'
      obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp hi'
      by_cases hh : i∈avail
      · exact Finset.mem_union_right _ (Classical.byContradiction (fun h=>hn (Finset.mem_sdiff.mpr ⟨hh,h⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha,hh⟩)
    have c := (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)
    have cs := Finset.card_union_le (coneSeamDrop avail role) (coneSharedMarkDrop avail role)
    change drop.card≤_ at cs
    omega
  refine ⟨S,pick,hSub,hLoss,hPick,?_,?_⟩
  · intro a b hab
    rw [←hRole a,←hRole b]
    have hs (i : S) : i.val∈avail\coneSeamDrop avail role :=
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp i.property).1,
        fun h=>(Finset.mem_sdiff.mp i.property).2 (Finset.mem_union_left _ h)⟩
    exact retained_cone_incoming_charges_pairwise_disjoint v vs hv avail role (hs a) (hs b)
      (fun h=>hab (Subtype.ext h))
  · intro a b h
    change coneIncomingMarkIndex (dir (pick a)) a.val = coneIncomingMarkIndex (dir (pick b)) b.val at h
    rw [←hRole a,←hRole b] at h
    have hs (i : S) : i.val∈avail\coneSharedMarkDrop avail role :=
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp i.property).1,
        fun h=>(Finset.mem_sdiff.mp i.property).2 (Finset.mem_union_right _ h)⟩
    exact Subtype.ext (incoming_mark_indices_injective_after_shared_mark_drop avail role _ (hs a) _ (hs b) h)

end
end JSP960.TrueFourCycle

