module

public import CriticalQueryTrueResidualSimplePathsThreeRootPlan
public import BookSingleSurvivalShortRoster
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open TerminalInvariants RemovalProcess BookJointSurvival
open BookSingleSurvival Catalog Visits Chronological RegisteredSupport SeedOrigin CanonicalDefect ActualShapeLabels
open ScaffoldClosure PriorCompetition VisitUnique DefectPaths
open scoped List Classical
noncomputable section
universe u
variable {Root : Type u} {g : Graph} {os : List Offer} {L : ℕ}
local instance : DecidableEq Offer := Classical.decEq _
local instance : DecidableEq (Address Root g os L) := Classical.decEq _
variable {plan : List (Call Root g os L × ℝ)} {fuel : ℕ} {get : Address Root g os L→ℝ}

theorem old_label_path_full
    (hinit : ∀ T ∈ os, Eligible g T) (roots : Call Root g os L→Prop)
    (row : Call Root g os L × ℝ) (hrow : row∈plan)
    (pre post : List (Event (Op Root g os L))) (q : Op Root g os L)
    (hSplit : trialsTrace plan fuel get = pre.map erase ++ .enter q.1 :: post.map erase)
    (hN : (trialsTrace plan fuel get).Nodup)
    (G : ExtraAt (spec hinit roots) pre.reverse q) :
    ∃ P : TrialSpine plan fuel get,
      (∀ a ∈ P.addresses, .enter a ∈ pre.map erase) ∧
      (G.before.state.data.rank G.y = 0 ∨
        ∃ hy : 0 < G.before.state.data.rank G.y, (G.before.owners.birth G.y hy).occ.1 ∈ P.addresses) := by
  by_cases h0 : G.before.state.data.rank G.y = 0
  · exact ⟨trial_empty_spine row hrow,by simp [trial_empty_spine,TrialSpine.addresses,ancestryAddresses],Or.inl h0⟩
  · let hy := Nat.pos_of_ne_zero h0
    let D := G.before.owners.birth G.y hy
    have hEnter : .enter D.occ ∈ pre :=
      List.mem_reverse.mp ((entered_mem _ _).mp D.occPast)
    have hMem : .enter D.occ.1 ∈ pre.map erase := List.mem_map.mpr ⟨_,hEnter,rfl⟩
    obtain ⟨P,hP⟩ := trial_spine_exists D.occ.1 (by
      rw [hSplit]; exact List.mem_append_left _ hMem)
    refine ⟨P,?_,Or.inr ⟨hy,BookSingleSurvival.ActualSpines.last_mem hP⟩⟩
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

def addresses (P Q : TrialSpine plan fuel get) : List (Address Root g os L) :=
  P.addresses ++ Q.addresses

/-- A true tracked defect gives both actual paths and the completely
typed chronological roster with *exactly one* copy of their common
stem. The birth map fixes the genuine two endpoints of the extra. -/
theorem short_actual_roster
    (hinit : ∀ T ∈ os, Eligible g T) (roots : Call Root g os L→Prop)
    (row : Call Root g os L × ℝ) (hrow : row∈plan)
    (pre post : List (Event (Op Root g os L))) (q : Op Root g os L)
    (hSplit : trialsTrace plan fuel get = pre.map erase ++ .enter q.1 :: post.map erase)
    (hN : (trialsTrace plan fuel get).Nodup)
    (G : ExtraAt (spec hinit roots) pre.reverse q)
    (seed : Finset Edge) (U : Finset Nat) (hOrigin : Origin seed U G.before.state) :
    ∃ (P Q : TrialSpine plan fuel get) (z : Address Root g os L → Nat),
      (P.addresses.getLast? = some q.1) ∧
      (∀ a ∈ addresses P Q, a ≠ q.1 → .enter a ∈ pre.map erase) ∧
      z q.1 = G.z ∧
      Set.InjOn z (↑(addresses P Q).toFinset : Set (Address Root g os L)) ∧
      (∀ a ∈ addresses P Q, BornOver a (z a)) ∧
      G.y ∈ U ∪ (addresses P Q).toFinset.image z := by
  have hEntry : .enter q.1 ∈ trialsTrace plan fuel get := by simp [hSplit]
  obtain ⟨P,hP⟩ := trial_spine_exists q.1 hEntry
  obtain ⟨Q,hQ,hOld⟩ := old_label_path_full hinit roots row hrow pre post q hSplit hN G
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
    · exact Or.inl h
    · exact Or.inr ⟨hy,List.mem_toFinset.mpr (List.mem_append_right _ h)⟩
  obtain ⟨z,hz,hZ,hBorn,hY'⟩ := actual_birth_labels hinit _ G seed U hOrigin _ hRoster hY
  exact ⟨P,Q,z,hP,hPre,hz,hZ,(fun a ha => hBorn a (List.mem_toFinset.mpr ha)),hY'⟩

theorem ancestry_map_offer (c : Call Root g os L) (p : List (OfferType os)) :
    (ancestryAddresses c p).map Prod.snd = p := by
  induction p generalizing c with
  | nil => rfl
  | cons a p ih => simp [ancestryAddresses,ih]

theorem short_roster_support
    (hinit : ∀ T ∈ os, Eligible g T) (roots : Call Root g os L→Prop)
    (pre post : List (Event (Op Root g os L))) (q : Op Root g os L)
    (hSplit : trialsTrace plan fuel get = pre.map erase ++ .enter q.1 :: post.map erase)
    (hN : (trialsTrace plan fuel get).Nodup)
    (G : ExtraAt (spec hinit roots) pre.reverse q)
    (seed : Finset Edge) (hSeed : G.before.state.data.seed = seed)
    (P Q : TrialSpine plan fuel get) (hP : P.addresses.getLast? = some q.1)
    (hPre : ∀ a ∈ addresses P Q, a ≠ q.1 → .enter a ∈ pre.map erase) :
    (HostFreeShape.support seed ((P.path++Q.path).map Subtype.val) G.z G.y).card ≥
      seed.card+2*(addresses P Q).toFinset.card+1 := by
  have hLast : q.1 ∈ addresses P Q := List.mem_append_left _ (BookSingleSurvival.ActualSpines.last_mem hP)
  obtain ⟨m,old,hI,hEnt,_,hOld,hCard⟩ :=
    retained_roster P.start Q.start P.path Q.path pre q hPre hLast
  have hRead (i : Fin m) : old i ∈ words pre.reverse := by
    have hPref : pre.map erase <+: trialsTrace plan fuel get :=
      ⟨.enter q.1 :: post.map erase,hSplit.symm⟩
    have hE : .enter (old i).1 ∈ pre.map erase := List.mem_map.mpr ⟨.enter (old i),hEnt i,rfl⟩
    have hOrd : [.read (old i).1,.enter (old i).1] <+ trialsTrace plan fuel get := by
      rcases List.mem_append.mp (hOld i) with hh|hh
      · exact P.prior_read hh
      · exact Q.prior_read hh
    obtain ⟨b,hb,he⟩ := List.mem_map.mp (earlier_read_survives_prefix hN hPref hE hOrd)
    have hE' : b = .read (old i) := erase_injective (he.trans (by rfl))
    exact words_of_read (List.mem_reverse.mpr (hE' ▸ hb))
  have hMaps : (addresses P Q).map Prod.snd = P.path++Q.path := by
    simp [addresses,TrialSpine.addresses,ancestry_map_offer]
  have hMarks (a : Address Root g os L) (ha : a ∈ addresses P Q) : a.2 ∈ P.path++Q.path :=
    hMaps ▸ List.mem_map.mpr ⟨a,ha,rfl⟩
  change m+1 = (addresses P Q).toFinset.card at hCard
  rw [← hCard]
  exact HostFreeShape.closed_support_count hinit _ G seed hSeed _ (hMarks _ hLast)
    m old hI (fun i => List.mem_reverse.mpr (hEnt i)) hRead (fun i => hMarks _ (hOld i))


end
end JSP960.TerminalDegreeAdaptive.ManySpines

