module

public import TerminalDegreePhysicalCapProgram
public import TerminalDegreeVisitCap
@[expose] public section

/-! Exact correspondence between the implemented checkpoint counter
and the geometric entered-path roster. The budget truncates only
selected paths, never a competitor's actual side message. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.BookSingleSurvival Catalog Visits PriorCompetition
open scoped List
noncomputable section
variable {R V : Type*} {g : JSP960.TerminalInvariants.Graph}
  {os : List JSP960.RemovalProcess.Offer} {L : ℕ}

private def entryKeys {O : Type*} : List (Event O)→List (Option O)
  | []=>[]
  | .read _::l=>entryKeys l
  | .enter x::l=>some x::entryKeys l

private theorem entryKeys_filterMap {O : Type*} (l : List (Event O)) :
    entryKeys l=l.filterMap (fun e=>match e with
      | .enter o=>some (some o) | .read _=>none) := by
  induction l with
  | nil => rfl
  | cons e xs ih => cases e <;> simp [entryKeys,ih]

private theorem entryKeys_length {O : Type*} (l : List (Event O)) :
    (entryKeys l).length=l.countP degreeEntryBit := by
  induction l with
  | nil => rfl
  | cons e xs ih => cases e <;> simp [entryKeys,List.countP_cons,degreeEntryBit,ih,Nat.add_comm]

private theorem entryKeys_mem {O : Type*} (l : List (Event O)) (o : O) :
    some o∈entryKeys l ↔ Event.enter o∈l := by
  induction l with
  | nil => simp [entryKeys]
  | cons e xs ih => cases e <;> simp [entryKeys,ih,eq_comm]

private theorem entryKeys_nodup {O : Type*} (l : List (Event O)) (h : l.Nodup) :
    (entryKeys l).Nodup := by
  induction l with
  | nil => simp [entryKeys]
  | cons e xs ih =>
    have hh := List.nodup_cons.mp h
    cases e with
    | read o => exact ih hh.2
    | enter o => exact List.nodup_cons.mpr ⟨fun hx=>hh.1 ((entryKeys_mem xs o).mp hx),ih hh.2⟩

theorem degree_trace_entry_card_eq_count
    (l : List (Event (Address R g os L))) (h : l.Nodup) :
    (degreeTraceEntries l).card=l.countP degreeEntryBit := by
  classical
  have h' : (entryKeys l).toFinset.card=l.countP degreeEntryBit := by
    rw [List.toFinset_card_of_nodup (entryKeys_nodup l h),entryKeys_length]
  convert h' using 1
  unfold degreeTraceEntries
  congr 2
  · exact Subsingleton.elim _ _
  · clear h h'
    induction l with
    | nil => rfl
    | cons e xs ih => cases e <;> simp [entryKeys,ih]

theorem degree_has_prefix_of_entry_count {O : Type*} (l : List (Event O))
    (k : ℕ) (hk : k≤l.countP degreeEntryBit) :
    ∃ a b,l=a++b ∧ a.countP degreeEntryBit=k := by
  induction l generalizing k with
  | nil => exact ⟨[],[],rfl,by simpa [eq_comm] using hk⟩
  | cons e l ih =>
    by_cases h : k=0
    · exact ⟨[],e::l,rfl,h.symm⟩
    · cases e with
      | read o =>
        have hh : k≤l.countP degreeEntryBit := by simpa [List.countP_cons,degreeEntryBit] using hk
        obtain ⟨a,b,ha,hB⟩:=ih k hh
        exact ⟨.read o::a,b,by rw [List.cons_append,ha],by simp [List.countP_cons,degreeEntryBit,hB]⟩
      | enter o =>
        have hh : k-1≤l.countP degreeEntryBit := by
          simp only [List.countP_cons,degreeEntryBit,if_true] at hk
          omega
        obtain ⟨a,b,ha,hB⟩:=ih (k-1) hh
        exact ⟨.enter o::a,b,by rw [List.cons_append,ha],by simp [List.countP_cons,degreeEntryBit,hB]; omega⟩

theorem degree_many_entries_have_bounded_depth_routes
    [LinearOrder V] (c : Call R g os L) (fuel budget : ℕ) (t : V)
    (get : Address R g os L→V)
    (hN : (canonicalVisits c fuel t get).1.Nodup)
    (hCap : budget<(canonicalVisits c fuel t get).1.countP degreeEntryBit) :
    ∃ a b,(canonicalVisits c fuel t get).1=a++b ∧
      (degreeTraceEntries a).card=budget+1 ∧
      ∀ q,Event.enter q∈a → ∃ p : List (OfferType os),
      p.length≤fuel ∧ p.length≤budget+1 ∧
      (ancestryAddresses c p).getLast?=some q ∧ pathConditions get fuel c t p := by
  obtain ⟨a,b,hS,hA⟩:=degree_has_prefix_of_entry_count _ (budget+1) hCap
  have ha : a.Nodup := (List.nodup_append.mp (hS ▸ hN)).1
  refine ⟨a,b,hS,(degree_trace_entry_card_eq_count a ha).trans hA,?_⟩
  intro q hq
  obtain ⟨pre,rest,hPre⟩:=List.append_of_mem hq
  have hO : (canonicalVisits c fuel t get).1=pre++Event.enter q::(rest++b) := by
    rw [hS,hPre,List.append_assoc]
    rfl
  obtain ⟨p,hL,hC,hLast,hP⟩:=degree_ancestry_count_at_entry c fuel t get q pre (rest++b) hO hN
  have hAb : pre++[Event.enter q] <+: a := ⟨rest,by rw [hPre,List.append_assoc]; rfl⟩
  have hN' := hAb.sublist.nodup ha
  rw [degree_trace_entry_card_eq_count _ hN'] at hC
  have hh : (pre++[Event.enter q]).countP degreeEntryBit≤budget+1 := by
    have he := congrArg (fun l : List (Event (Address R g os L))=>l.countP degreeEntryBit) hAb.choose_spec
    dsimp only at he
    rw [List.countP_append,hA] at he
    omega
  exact ⟨p,hL,hC.trans hh,hLast,hP⟩

#print axioms degree_many_entries_have_bounded_depth_routes
end
end JSP960.TerminalDegreeAdaptive
