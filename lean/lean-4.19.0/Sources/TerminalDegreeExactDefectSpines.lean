module

public import TerminalDegreeSingleDefectSpines
public import TerminalDegreeExactDefectBirthLabels
public import BookSingleSurvivalShortCodeHit
@[expose] public section

/-!
# True first extra in the single-root degree scan

Exactly two genuine earlier ancestral paths are retained. The newer
mark is the last birth of the first path, the older mark is either
one of the original two seed labels or has its own genuine containing
path. Clock constraints retain each competition loser.
-/
namespace JSP960.TerminalDegreeAdaptive
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival Catalog Visits PriorCompetition DefectPaths VisitUnique
open CanonicalDefect Chronological ScaffoldClosure SeedOrigin ShortRoster RegisteredSupport ActualShapeLabels
open scoped List
noncomputable section
variable {R : Type*} {g : Graph} {os : List Offer} {L : ℕ}
local instance : DecidableEq Offer := Classical.decEq _
local instance : DecidableEq (Address R g os L) := Classical.decEq _

theorem degree_single_defect_spines_exact_births
    (hi : ∀ T∈os,Eligible g T) (c : Call R g os L) (fuel : ℕ) (t : ℝ)
    (get : Address R g os L→ℝ)
    (pre post : List (Event (Op R g os L))) (q : Op R g os L)
    (split : DegreeTrace c fuel t get=pre.map erase ++ .enter q.1::post.map erase)
    (hN : (DegreeTrace c fuel t get).Nodup)
    (G : ExtraAt (spec hi (·=c)) pre.reverse q)
    (seed : Finset Edge) (U : Finset ℕ) (hO : Origin seed U G.before.state)
    (hInitial : ∀ v∈U,v∈G.before.state.known ∧ G.before.state.data.rank v=0) :
    ∃ (p s : List (OfferType os)) (z : Address R g os L→ℕ),
      p.length≤fuel ∧ s.length≤fuel ∧
      pathConditions get fuel c t p ∧ pathConditions get fuel c t s ∧
      (ancestryAddresses c p).getLast?=some q.1 ∧
      z q.1=G.z ∧
      Set.InjOn z (↑(DegreeSpineCodes c p s).toFinset : Set (Address R g os L)) ∧
      (∀ a∈DegreeSpineCodes c p s,BornOver a (z a)) ∧
      G.y∈U ∪ (DegreeSpineCodes c p s).toFinset.image z ∧
      (∀ o∈DegreeSpineCodes c p s,z o∉U) ∧
      (∀ o∈(DegreeSpineCodes c p s).toFinset.erase q.1,
        ∃ h : 0<G.before.state.data.rank (z o), (G.before.owners.birth (z o) h).occ.1=o) ∧
      q.1∉ancestryAddresses c s ∧
      ((G.y∈U ∧ s=[]) ∨ ∃ o, (ancestryAddresses c s).getLast?=some o ∧ z o=G.y) := by
  classical
  have hEntry : .enter q.1∈DegreeTrace c fuel t get := by simp [split]
  obtain ⟨p,_,hP,hLast,hSub,hCp⟩:=actual_path_with_competitor_losses c fuel t get q.1 hEntry
  have hOld :
      ∃ s : List (OfferType os),s.length≤fuel ∧ pathConditions get fuel c t s ∧
        (∀ a∈ancestryAddresses c s,.enter a∈pre.map erase) ∧
        ((G.before.state.data.rank G.y=0 ∧ s=[]) ∨ ∃ hz : 0<G.before.state.data.rank G.y,
          (ancestryAddresses c s).getLast?=some (G.before.owners.birth G.y hz).occ.1) := by
    by_cases h0 : G.before.state.data.rank G.y=0
    · refine ⟨[],by simp,?_,by simp [ancestryAddresses],Or.inl ⟨h0,rfl⟩⟩
      cases fuel <;> trivial
    let hz := Nat.pos_of_ne_zero h0
    let D := G.before.owners.birth G.y hz
    have hEntry' : .enter D.occ∈pre :=
      List.mem_reverse.mp ((entered_mem _ _).mp D.occPast)
    have hTime : .enter D.occ.1∈pre.map erase := List.mem_map.mpr ⟨_,hEntry',rfl⟩
    have ht : .enter D.occ.1∈DegreeTrace c fuel t get := by
      rw [split]
      exact List.mem_append_left _ hTime
    obtain ⟨s,_,hl,hlast,horder,hC⟩:=actual_path_with_competitor_losses c fuel t get _ ht
    refine ⟨s,hl,hC,?_,Or.inr ⟨hz,hlast⟩⟩
    obtain ⟨early,rest,hB⟩:=List.append_of_mem hTime
    have hActual : DegreeTrace c fuel t get=early++ .enter D.occ.1::(rest++ .enter q.1::post.map erase) := by
      rw [split,hB,List.append_assoc]
      rfl
    intro a ha
    by_cases hn : a=D.occ.1
    · exact hn.symm ▸ hTime
    · rw [hB]
      exact List.mem_append_left _ (selected_ancestors_before_last c s early _ D.occ.1
        (hActual ▸ hN) (hActual ▸ horder) hlast a ha hn)
  obtain ⟨s,hS,hCs,hBefore,hy⟩:=hOld
  have hPre (a : Address R g os L) (hm : a∈DegreeSpineCodes c p s) (hn : a≠q.1) :
      .enter a∈pre.map erase := by
    rcases List.mem_append.mp hm with hh|hh
    · exact selected_ancestors_before_last c p _ _ _
        (split ▸ hN) (split ▸ hSub) hLast a hh hn
    · exact hBefore a hh
  have hRoster (a : Address R g os L) (ha : a∈(DegreeSpineCodes c p s).toFinset) (hne : a≠q.1) :
      ∃ o : Op R g os L,o.1=a ∧ .enter o∈pre.reverse ∧ o∈words pre.reverse := by
    have aMem := List.mem_toFinset.mp ha
    have he := hPre a aMem hne
    have hp : pre.map erase <+: DegreeTrace c fuel t get :=
      ⟨.enter q.1::post.map erase,split.symm⟩
    have haEntry : .enter a∈DegreeTrace c fuel t get := hp.sublist.subset he
    have hOrder := canonical_entry_has_prior_read c fuel t get a haEntry
    have hRead := earlier_read_survives_prefix hN hp he hOrder
    obtain ⟨e,hm,hEq⟩:=List.mem_map.mp he
    cases e with
    | read o => simp [erase] at hEq
    | enter o =>
      have hh : o.1=a := Event.enter.inj hEq
      have hRead' : .read o.1∈pre.map erase := hh.symm ▸ hRead
      obtain ⟨b,hb,hbEq⟩:=List.mem_map.mp hRead'
      have hE : b=.read o := erase_injective (hbEq.trans (by rfl))
      exact ⟨o,hh,List.mem_reverse.mpr hm,words_of_read (List.mem_reverse.mpr (hE ▸ hb))⟩
  have hY : G.before.state.data.rank G.y=0 ∨
      ∃ hz : 0<G.before.state.data.rank G.y,
        (G.before.owners.birth G.y hz).occ.1∈(DegreeSpineCodes c p s).toFinset := by
    rcases hy with h|⟨hz,hm⟩
    · exact Or.inl h.1
    · exact Or.inr ⟨hz,List.mem_toFinset.mpr (List.mem_append_right _ (ActualSpines.last_mem hm))⟩
  obtain ⟨z,hz,hZ,hBorn,hY',hUF,hOwn⟩:=degree_actual_birth_labels_with_seed hi _ G seed U hO hInitial _ hRoster hY
  have hNotQ : q.1∉ancestryAddresses c s := by
    intro h
    have hQ := hBefore _ h
    rw [split,List.nodup_append'] at hN
    exact hN.2.2 hQ List.mem_cons_self
  refine ⟨p,s,z,hP,hS,hCp,hCs,hLast,hz,hZ,
    (fun a ha=>hBorn a (List.mem_toFinset.mpr ha)),hY',
    (fun a ha=>hUF a (List.mem_toFinset.mpr ha)),hOwn,hNotQ,?_⟩
  rcases hy with ⟨h0,hn⟩|⟨hy,hYlast⟩
  · exact Or.inl ⟨hO.2 _ G.yOld h0,hn⟩
  · let o := (G.before.owners.birth G.y hy).occ.1
    have ho : o∈ancestryAddresses c s := ActualSpines.last_mem hYlast
    have hInv : o∈(DegreeSpineCodes c p s).toFinset.erase q.1 :=
      Finset.mem_erase.mpr ⟨fun h=>hNotQ (h ▸ ho),
        List.mem_toFinset.mpr (List.mem_append_right _ ho)⟩
    obtain ⟨hP,hA⟩:=hOwn _ hInv
    have he : (G.before.owners.birth (z o) hP).occ =
        (G.before.owners.birth G.y hy).occ := Subtype.ext hA
    exact Or.inr ⟨o,hYlast,same_recorded_birth G.before.owners hP hy he⟩

#print axioms degree_single_defect_spines_exact_births
end
end JSP960.TerminalDegreeAdaptive
