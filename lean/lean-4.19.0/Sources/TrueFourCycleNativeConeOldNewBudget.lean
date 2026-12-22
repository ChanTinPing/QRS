module

public import TrueFourCycleNativeActualRepickBudget
@[expose] public section

/-! The all-reachable interval union, rather than the paid-old
subcollection, determines which future paired ports must be
discarded. At most two exterior ordinal positions per old route
can touch a past resource. Together with the three-position
incoming repick loss this gives a five-position budget per job. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped List BigOperators
noncomputable section
variable {L : ℕ}

theorem consecutive_cone_is_interval (dir : Bool) (xs : List (Fin L))
    (hChain : xs.IsChain (fun i j=>if dir then j.val=i.val+1 else i.val=j.val+1)) :
    ∃ lo hi : ℕ,∀ i : Fin L,i∈xs ↔ lo ≤ i.val ∧ i.val ≤ hi := by
  cases xs with
  | nil => exact ⟨1,0,by intro i; simp; omega⟩
  | cons a as =>
    have hPos : 0<(a::as).length := by simp
    cases dir
    · have hCh : (a::as).IsChain (fun i j=>i.val=j.val+1) := by simpa using hChain
      have idx (j : ℕ) (hj : j<(a::as).length) : (a::as)[j].val+j=a.val := by
        cases j with
        | zero => simp
        | succ k =>
          have hp := descending_cone_route_index a as hCh k (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hj)
          simpa only [List.getElem_cons_succ,Nat.succ_eq_add_one,Nat.add_assoc] using hp
      let lower := (a::as)[(a::as).length-1]'(by omega)
      have hLower : lower.val+((a::as).length-1)=a.val := idx _ (by omega)
      refine ⟨lower.val,a.val,?_⟩
      intro i
      constructor
      · intro hi
        obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hi
        have hI := idx j hj
        rw [he] at hI
        omega
      · rintro ⟨h₁,h₂⟩
        let j := a.val-i.val
        have hj : j<(a::as).length := by
          rw [List.length_cons] at hLower ⊢
          dsimp only [j]
          omega
        refine List.mem_iff_getElem.mpr ⟨j,hj,Fin.ext ?_⟩
        have hI := idx j hj
        have hj' : j=a.val-i.val := rfl
        omega
    · have hCh : (a::as).IsChain (fun i j=>j.val=i.val+1) := by simpa using hChain
      have idx (j : ℕ) (hj : j<(a::as).length) : (a::as)[j].val=a.val+j := by
        cases j with
        | zero => simp
        | succ k =>
          have hp := ascending_cone_route_index a as hCh k (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hj)
          simpa only [List.getElem_cons_succ,Nat.succ_eq_add_one,Nat.add_assoc] using hp
      refine ⟨a.val,a.val+(a::as).length-1,?_⟩
      intro i
      constructor
      · intro hi
        obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hi
        have hI := idx j hj
        rw [he] at hI
        omega
      · rintro ⟨h₁,h₂⟩
        let j := i.val-a.val
        have hj : j<(a::as).length := by
          rw [List.length_cons] at h₂ ⊢
          dsimp only [j]
          omega
        refine List.mem_iff_getElem.mpr ⟨j,hj,Fin.ext ?_⟩
        have hI := idx j hj
        have hj' : j=i.val-a.val := rfl
        omega

def coneExteriorBorder (W : Finset (Fin L)) : Finset (Fin L) := by
  classical
  exact Finset.univ.filter (fun i=>i∉W ∧ ∃ j∈W,j.val+1=i.val ∨ i.val+1=j.val)

def isolatedOrdinalBoundary (lo hi : ℕ) : Finset (Fin L) :=
  (Finset.univ.filter (fun i=>i.val+1=lo)) ∪ (Finset.univ.filter (fun i : Fin L=>i.val=hi+1))

theorem isolatedOrdinalBoundary_card (lo hi : ℕ) :
    (isolatedOrdinalBoundary (L:=L) lo hi).card≤2 := by
  classical
  have hlo : (Finset.univ.filter (fun i : Fin L=>i.val+1=lo)).card≤1 :=
    Finset.card_le_one.mpr (by
      intro a ha b hb
      apply Fin.ext
      have ea := (Finset.mem_filter.mp ha).2
      have eb := (Finset.mem_filter.mp hb).2
      omega)
  have hhi : (Finset.univ.filter (fun i : Fin L=>i.val=hi+1)).card≤1 :=
    Finset.card_le_one.mpr (by
      intro a ha b hb
      apply Fin.ext
      exact (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  exact (Finset.card_union_le _ _).trans (by omega)

theorem union_cone_exterior_border_card
    {J : Type*} [Fintype J]
    (dir : J→Bool) (jobs : J→List (Fin L))
    (hRoute : ∀ j,(jobs j).IsChain (fun a b=>if dir j then b.val=a.val+1 else a.val=b.val+1)) :
    (coneExteriorBorder (Finset.univ.biUnion (fun j=>(jobs j).toFinset))).card≤2*Fintype.card J := by
  classical
  choose lo hi hh using (fun j=>consecutive_cone_is_interval (dir j) (jobs j) (hRoute j))
  let W := Finset.univ.biUnion (fun j=>(jobs j).toFinset)
  have hSub : coneExteriorBorder W⊆Finset.univ.biUnion (fun j=>isolatedOrdinalBoundary (lo j) (hi j)) := by
    intro i hI
    obtain ⟨_,hn,j,hj,hAdj⟩ := Finset.mem_filter.mp hI
    obtain ⟨k,hk,hJ⟩ := Finset.mem_biUnion.mp hj
    have hIK : ¬ (lo k ≤ i.val ∧ i.val ≤ hi k) :=
      fun hh' => hn (Finset.mem_biUnion.mpr ⟨k,hk,List.mem_toFinset.mpr ((hh k i).mpr hh')⟩)
    obtain ⟨hL,hH⟩ := (hh k j).mp (List.mem_toFinset.mp hJ)
    refine Finset.mem_biUnion.mpr ⟨k,hk,?_⟩
    rcases hAdj with ha|ha
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)
  refine (Finset.card_le_card hSub).trans (Finset.card_biUnion_le.trans ?_)
  simpa [mul_comm] using Finset.sum_le_sum (s:=Finset.univ) (fun j _=>isolatedOrdinalBoundary_card (L:=L) (lo j) (hi j))

theorem cone_future_port_disjoint_from_all_touched
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (W : Finset (Fin L)) (i j : Fin L) (d e : Bool)
    (hi : i∉W) (hIB : i∉coneExteriorBorder W) (hj : j∈W) :
    Disjoint (coneIncomingCharge v vs d i) (coneIncomingCharge v vs e j) := by
  classical
  let dir : Fin L→Bool := fun k=>if k=i then d else e
  have hn : i≠j := fun he=>hi (he.symm ▸ hj)
  have hd : dir i=d := by simp [dir]
  have he : dir j=e := by simp [dir,hn.symm]
  rw [←hd,←he]
  by_contra h
  apply hIB
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,j,hj,?_⟩
  rcases lt_or_gt_of_ne (show i.val≠j.val from fun h=>hn (Fin.ext h)) with hlt|hgt
  · exact Or.inr (distinct_cone_incoming_charges_intersect_only_at_turn v vs hv dir i j hlt |>.mp h |>.2.2).symm
  · exact Or.inl (distinct_cone_incoming_charges_intersect_only_at_turn v vs hv dir j i hgt |>.mp (fun hd=>h hd.symm) |>.2.2).symm

theorem joint_cone_old_new_port_budget
    {J : Type*} [Fintype J] [LinearOrder J]
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (dir : J→Bool) (jobs : J→List (Fin L))
    (hRoute : ∀ j,(jobs j).IsChain (fun a b=>if dir j then b.val=a.val+1 else a.val=b.val+1)) :
    let W := Finset.univ.biUnion (fun j=>(jobs j).toFinset)
    ∃ (old : Finset (Fin L)) (pick : old→J),
      ((W\old)∪coneExteriorBorder W).card≤5*Fintype.card J ∧
      (∀ i : old,i.val∈(jobs (pick i)).dropLast) ∧
      (∀ a b : old,a≠b →
        Disjoint (coneIncomingCharge v vs (dir (pick a)) a.val)
          (coneIncomingCharge v vs (dir (pick b)) b.val)) ∧
      (∀ i : Fin L,i∉W → i∉coneExteriorBorder W →
        ∀ j : J,∀ k∈jobs j,∀ d,
          Disjoint (coneIncomingCharge v vs d i) (coneIncomingCharge v vs (dir j) k)) := by
  classical
  intro W
  obtain ⟨old,pick,hDrop,hPick,hDisj⟩ :=
    actual_cone_incoming_repick_at_most_three_per_job v vs hv dir jobs hRoute
  refine ⟨old,pick,?_,hPick,hDisj,?_⟩
  · have hB := union_cone_exterior_border_card dir jobs hRoute
    have hU := Finset.card_union_le (W\old) (coneExteriorBorder W)
    change (W\old).card≤3*Fintype.card J at hDrop
    change (coneExteriorBorder W).card≤2*Fintype.card J at hB
    omega
  · intro i hi hB j k hk d
    exact cone_future_port_disjoint_from_all_touched v vs hv W i k d (dir j) hi hB
      (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,List.mem_toFinset.mpr hk⟩)

end
end JSP960.TrueFourCycle

