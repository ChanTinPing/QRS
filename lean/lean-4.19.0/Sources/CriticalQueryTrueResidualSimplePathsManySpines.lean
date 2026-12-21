module

public import BookSingleSurvivalActualSpines
public import CriticalQueryTrueResidualSimplePathsPrivateProduct
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open TerminalInvariants RemovalProcess BookJointSurvival
open BookSingleSurvival Catalog Visits Chronological RegisteredSupport SeedOrigin CanonicalDefect
open ScaffoldClosure PriorCompetition VisitUnique DefectPaths
open scoped List
noncomputable section
universe u
variable {Root : Type u} {g : Graph} {os : List Offer} {L : ℕ}
local instance : DecidableEq Offer := Classical.decEq _
local instance : DecidableEq (Address Root g os L) := Classical.decEq _

def trialsTrace (plan : List (Call Root g os L × ℝ)) (fuel : ℕ) (get : Address Root g os L→ℝ) :=
  plan.flatMap (fun row=>(canonicalVisits row.1 fuel row.2 get).1)

structure TrialSpine (plan : List (Call Root g os L×ℝ)) (fuel : ℕ)
    (get : Address Root g os L→ℝ) where
  start : Call Root g os L
  limit : ℝ
  path : List (OfferType os)
  origin : (start,limit)∈plan
  lengthBound : path.length≤fuel
  conditions : pathConditions get fuel start limit path
  ordered : ancestryEntries start path <+ trialsTrace plan fuel get

variable {plan : List (Call Root g os L×ℝ)} {fuel : ℕ} {get : Address Root g os L→ℝ}

theorem row_trace_sublist (row : Call Root g os L×ℝ) (hr : row∈plan) :
    (canonicalVisits row.1 fuel row.2 get).1 <+ trialsTrace plan fuel get := by
  unfold trialsTrace
  induction plan with
  | nil => simp at hr
  | cons r rs ih =>
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp hr with rfl|hr
    · exact List.sublist_append_left _ _
    · exact (ih hr).trans (List.sublist_append_right _ _)

theorem trial_spine_exists (q : Address Root g os L)
    (h : .enter q∈trialsTrace plan fuel get) :
    ∃ P : TrialSpine plan fuel get,(ancestryAddresses P.start P.path).getLast?=some q := by
  obtain ⟨row,hr,hq⟩:=List.mem_flatMap.mp h
  obtain ⟨p,_,hp,hf,hSub,hCond⟩ :=
    actual_path_with_competitor_losses row.1 fuel row.2 get q hq
  exact ⟨⟨row.1,row.2,p,hr,hp,hCond,hSub.trans (row_trace_sublist row hr)⟩,hf⟩

def trial_empty_spine (row : Call Root g os L×ℝ) (hr : row∈plan) : TrialSpine plan fuel get := by
  refine ⟨row.1,row.2,[],hr,Nat.zero_le _,?_,List.nil_sublist _⟩
  cases fuel <;> trivial

abbrev TrialSpine.addresses (P : TrialSpine plan fuel get) := ancestryAddresses P.start P.path

theorem TrialSpine.mem_entry (P : TrialSpine plan fuel get) {a : Address Root g os L}
    (ha : a∈P.addresses) : .enter a∈trialsTrace plan fuel get := by
  apply P.ordered.subset
  rw [ancestry_append_entry]
  exact List.mem_map.mpr ⟨a,ha,rfl⟩

theorem TrialSpine.prior_read (P : TrialSpine plan fuel get) {a : Address Root g os L}
    (ha : a∈P.addresses) : [.read a,.enter a] <+ trialsTrace plan fuel get := by
  obtain ⟨row,hrow,ha⟩:=List.mem_flatMap.mp (P.mem_entry ha)
  exact (canonical_entry_has_prior_read row.1 fuel row.2 get a ha).trans (row_trace_sublist row hrow)

theorem trial_spine_of_old_label
    (hinit : ∀ T ∈ os, Eligible g T) (roots : Call Root g os L→Prop)
    (row : Call Root g os L × ℝ) (hrow : row∈plan)
    (pre post : List (Event (Op Root g os L))) (q : Op Root g os L)
    (hSplit : trialsTrace plan fuel get = pre.map erase ++ .enter q.1 :: post.map erase)
    (hN : (trialsTrace plan fuel get).Nodup)
    (G : ExtraAt (spec hinit roots) pre.reverse q) :
    ∃ P : TrialSpine plan fuel get,
      (∀ a ∈ P.addresses, .enter a ∈ pre.map erase) ∧
      (G.before.state.data.rank G.y = 0 ∨ ∃ a ∈ P.addresses, G.y ∈ faceVerts a.2.1) := by
  by_cases h0 : G.before.state.data.rank G.y = 0
  · exact ⟨trial_empty_spine row hrow,by simp [trial_empty_spine,TrialSpine.addresses,ancestryAddresses],Or.inl h0⟩
  · let D := G.before.owners.birth G.y (Nat.pos_of_ne_zero h0)
    have hEnter : .enter D.occ ∈ pre :=
      List.mem_reverse.mp ((entered_mem _ _).mp D.occPast)
    have hMem : .enter D.occ.1 ∈ pre.map erase := List.mem_map.mpr ⟨_,hEnter,rfl⟩
    obtain ⟨P,hP⟩ := trial_spine_exists D.occ.1 (by rw [hSplit]; exact List.mem_append_left _ hMem)
    refine ⟨P,?_,Or.inr ⟨D.occ.1,BookSingleSurvival.ActualSpines.last_mem hP,?_⟩⟩
    · obtain ⟨early,rest,hB⟩ := List.append_of_mem hMem
      have hTran : trialsTrace plan fuel get =
          early ++ .enter D.occ.1 :: (rest ++ .enter q.1 :: post.map erase) := by
        rw [hSplit,hB,List.append_assoc]
        rfl
      intro v hv
      by_cases h : v = D.occ.1
      · exact h.symm ▸ hMem
      · rw [hB]
        exact List.mem_append_left _ (selected_ancestors_before_last P.start P.path
          early _ D.occ.1 (hTran ▸ hN) (hTran ▸ P.ordered) hP v hv h)
    · change G.y ∈ faceVerts ((spec hinit roots).kind D.occ)
      rw [D.vertices]
      simp

/-- Two actual canonical replays suffice, including when the second
spine is empty or both spines originate in the same root. Both paths
keep the true earlier-candidate failures, not only decreasing clocks. -/
theorem trial_actual_closed_spines
    (hinit : ∀ T ∈ os, Eligible g T) (roots : Call Root g os L→Prop)
    (row : Call Root g os L × ℝ) (hrow : row∈plan)
    (pre post : List (Event (Op Root g os L))) (q : Op Root g os L)
    (hSplit : trialsTrace plan fuel get = pre.map erase ++ .enter q.1 :: post.map erase)
    (hN : (trialsTrace plan fuel get).Nodup)
    (G : ExtraAt (spec hinit roots) pre.reverse q)
    (seed : Finset Edge) (U : Finset Nat) (hOrigin : Origin seed U G.before.state)
    (hSeed : ∀ e ∈ seed, e.1 ∈ U ∧ e.2 ∈ U)
    (hr : ∀ row∈plan,focusInside row.1 U) :
    ∃ (P Q : TrialSpine plan fuel get),
      (P.addresses.getLast? = some q.1) ∧
      let j := (P.addresses ++ Q.addresses).toFinset.card
      ∃ (V : Finset Nat) (E : Finset Edge),
        V.card ≤ U.card+j ∧ seed ⊆ E ∧ E ⊆ g.toFinset ∧
          E.card = seed.card+2*j+1 ∧ ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V := by
  have hEntry : .enter q.1 ∈ trialsTrace plan fuel get := by simp [hSplit]
  obtain ⟨P,hP⟩ := trial_spine_exists q.1 hEntry
  obtain ⟨Q,hQ,hY⟩ := trial_spine_of_old_label hinit roots row hrow pre post q hSplit hN G
  refine ⟨P,Q,hP,?_⟩
  apply closed_actual_scaffold hinit _ _ hN pre post hSplit G seed U hOrigin hSeed
    P.start Q.start P.path Q.path (hr _ P.origin) (hr _ Q.origin)
  · intro a ha hne
    rcases List.mem_append.mp ha with hh | hh
    · exact selected_ancestors_before_last P.start P.path _ _ _
        (hSplit ▸ hN) (hSplit ▸ P.ordered) hP a hh hne
    · exact hQ a hh
  · exact List.mem_append_left _ (BookSingleSurvival.ActualSpines.last_mem hP)
  · intro a ha
    exact (List.mem_append.mp ha).elim (fun h => P.prior_read h) (fun h => Q.prior_read h)
  · rcases hY with hY | ⟨a,ha,hVal⟩
    · exact Or.inl hY
    · exact Or.inr ⟨a,List.mem_append_right _ ha,hVal⟩


end
end JSP960.TerminalDegreeAdaptive.ManySpines

