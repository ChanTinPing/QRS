module

public import CriticalQueryTrueResidualSimplePathsManyBirthOwnership
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open BookSingleSurvival Catalog Visits BirthLedger OwnerLedger Chronological CanonicalDefect
open RegisteredSupport ScaffoldClosure SeedOrigin ActualShapeLabels PriorCompetition VisitUnique DefectPaths
open SeedAndAncestors
open scoped List
universe u
noncomputable section
variable {Root : Type u} {g : Graph} {os : List Offer} {L : Nat}
local instance : DecidableEq Offer := Classical.decEq _
local instance : DecidableEq (Address Root g os L) := Classical.decEq _
variable {plan : List (Call Root g os L × ℝ)} {fuel : ℕ} {get : Address Root g os L→ℝ}
theorem old_label_path_endpoint
    (hinit : ∀ T ∈ os, Eligible g T) (roots : Call Root g os L→Prop)
    (row : Call Root g os L × ℝ) (hrow : row∈plan)
    (pre post : List (Event (Op Root g os L))) (q : Op Root g os L)
    (hSplit : trialsTrace plan fuel get = pre.map erase ++ .enter q.1 :: post.map erase)
    (hN : (trialsTrace plan fuel get).Nodup)
    (G : ExtraAt (spec hinit roots) pre.reverse q) :
    ∃ P : TrialSpine plan fuel get,
      (∀ a ∈ P.addresses, .enter a ∈ pre.map erase) ∧
      ((G.before.state.data.rank G.y = 0 ∧ P.addresses=[]) ∨
        ∃ hy : 0 < G.before.state.data.rank G.y, P.addresses.getLast? = some (G.before.owners.birth G.y hy).occ.1) := by
  by_cases h0 : G.before.state.data.rank G.y = 0
  · exact ⟨trial_empty_spine row hrow,by simp [trial_empty_spine,TrialSpine.addresses,ancestryAddresses],Or.inl ⟨h0,rfl⟩⟩
  · let hy := Nat.pos_of_ne_zero h0
    let D := G.before.owners.birth G.y hy
    have hEnter : .enter D.occ ∈ pre :=
      List.mem_reverse.mp ((entered_mem _ _).mp D.occPast)
    have hMem : .enter D.occ.1 ∈ pre.map erase := List.mem_map.mpr ⟨_,hEnter,rfl⟩
    obtain ⟨P,hP⟩ := trial_spine_exists D.occ.1 (by
      rw [hSplit]; exact List.mem_append_left _ hMem)
    refine ⟨P,?_,Or.inr ⟨hy,hP⟩⟩
    obtain ⟨early,rest,hB⟩ := List.append_of_mem hMem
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

theorem short_actual_roster_endpoints
    (hinit : ∀ T ∈ os, Eligible g T) (roots : Call Root g os L→Prop)
    (row : Call Root g os L × ℝ) (hrow : row∈plan)
    (pre post : List (Event (Op Root g os L))) (q : Op Root g os L)
    (hSplit : trialsTrace plan fuel get = pre.map erase ++ .enter q.1 :: post.map erase)
    (hN : (trialsTrace plan fuel get).Nodup)
    (G : ExtraAt (spec hinit roots) pre.reverse q)
    (seed : Finset Edge) (U : Finset Nat) (hOrigin : Origin seed U G.before.state)
    (hInitial : ∀ x∈U,x∈G.before.state.known ∧ G.before.state.data.rank x=0) :
    ∃ (P Q : TrialSpine plan fuel get) (z : Address Root g os L → Nat),
      (P.addresses.getLast? = some q.1) ∧
      (∀ a ∈ addresses P Q, a ≠ q.1 → .enter a ∈ pre.map erase) ∧
      z q.1 = G.z ∧
      Set.InjOn z (↑(addresses P Q).toFinset : Set (Address Root g os L)) ∧
      (∀ a ∈ addresses P Q, BornOver a (z a)) ∧
      G.y ∈ U ∪ (addresses P Q).toFinset.image z ∧ (∀ a∈addresses P Q,z a∉U) ∧
      (∀ o∈(addresses P Q).toFinset.erase q.1,∃ h : 0<G.before.state.data.rank (z o),
        (G.before.owners.birth (z o) h).occ.1=o) ∧
      ((G.y∈U ∧ Q.addresses=[]) ∨ ∃ l, Q.addresses.getLast?=some l ∧ z l=G.y) := by
  have hEntry : .enter q.1 ∈ trialsTrace plan fuel get := by simp [hSplit]
  obtain ⟨P,hP⟩ := trial_spine_exists q.1 hEntry
  obtain ⟨Q,hQ,hOld⟩ := old_label_path_endpoint hinit roots row hrow pre post q hSplit hN G
  have hPre (a : Address Root g os L) (hm : a ∈ addresses P Q) (hne : a ≠ q.1) :
      .enter a ∈ pre.map erase := by
    rcases List.mem_append.mp hm with hh | hh
    · exact selected_ancestors_before_last P.start P.path _ _ _
        (hSplit ▸ hN) (hSplit ▸ P.ordered) hP a hh hne
    · exact hQ a hh
  have hRoster (a : Address Root g os L) (ha : a ∈ (addresses P Q).toFinset) (hne : a ≠ q.1) :
      ∃ o : Op Root g os L, o.1 = a ∧ .enter o ∈ pre.reverse ∧ o ∈ words pre.reverse := by
    have hA := List.mem_toFinset.mp ha
    have he := hPre a hA hne
    have hp : pre.map erase <+: trialsTrace plan fuel get :=
      ⟨.enter q.1 :: post.map erase,hSplit.symm⟩
    have hOrder : [.read a,.enter a] <+ trialsTrace plan fuel get := by
      rcases List.mem_append.mp hA with h|h
      · exact P.prior_read h
      · exact Q.prior_read h
    have hRead := earlier_read_survives_prefix hN hp he hOrder
    obtain ⟨e,hm,hEq⟩ := List.mem_map.mp he
    cases e with
    | read o => simp [erase] at hEq
    | enter o =>
      have hh : o.1 = a := Event.enter.inj hEq
      have hRead' : .read o.1 ∈ pre.map erase := hh.symm ▸ hRead
      obtain ⟨b,hb,hbEq⟩ := List.mem_map.mp hRead'
      have hE : b = .read o := erase_injective (hbEq.trans (by rfl))
      exact ⟨o,hh,List.mem_reverse.mpr hm,words_of_read (List.mem_reverse.mpr (hE ▸ hb))⟩
  have hY : G.before.state.data.rank G.y = 0 ∨
      ∃ hi : 0 < G.before.state.data.rank G.y,
        (G.before.owners.birth G.y hi).occ.1 ∈ (addresses P Q).toFinset := by
    rcases hOld with h | ⟨hy,h⟩
    · exact Or.inl h.1
    · exact Or.inr ⟨hy,List.mem_toFinset.mpr (List.mem_append_right _ (BookSingleSurvival.ActualSpines.last_mem h))⟩
  obtain ⟨z,hz,hZ,hBorn,hY'⟩ := actual_birth_labels_owned hinit _ G seed U hOrigin hInitial _ hRoster hY
  refine ⟨P,Q,z,hP,hPre,hz,hZ,(fun a ha => hBorn a (List.mem_toFinset.mpr ha)),hY'.1,
    (fun a ha=>hY'.2.1 a (List.mem_toFinset.mpr ha)),hY'.2.2,?_⟩
  rcases hOld with h0|⟨hy,hLast⟩
  · exact Or.inl ⟨hOrigin.2 _ G.yOld h0.1,h0.2⟩
  · let l := (G.before.owners.birth G.y hy).occ.1
    have hMem := BookSingleSurvival.ActualSpines.last_mem hLast
    have hNe : l≠q.1 := by
      intro e
      have hm := hQ l hMem
      have hN' := hN
      rw [hSplit] at hN'
      rw [e] at hm
      exact (List.nodup_append.mp hN').2.2 _ hm _ List.mem_cons_self rfl
    have hMark : l∈(addresses P Q).toFinset.erase q.1 :=
      Finset.mem_erase.mpr ⟨hNe,List.mem_toFinset.mpr (List.mem_append_right _ hMem)⟩
    obtain ⟨p,hBirth⟩ := hY'.2.2 l hMark
    exact Or.inr ⟨l,hLast,same_recorded_birth G.before.owners _ _ (Subtype.ext hBirth)⟩

end
end JSP960.TerminalDegreeAdaptive.ManySpines
