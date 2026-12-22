module

public import TerminalDegreeTrackedSingleRoot
public import TerminalDegreeInstrumentedScanner
public import TerminalDegreeCensoredTrace
@[expose] public section

/-! A concrete shared-clock token names real reads by the physical
triangle and dummy entry checkpoints by (fresh trial index, address).
Clean chronological state makes this map injective on a true trace. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival Catalog Visits BirthLedger OwnerLedger Chronological CanonicalDefect RegisteredSupport
open scoped List
noncomputable section

theorem degree_words_reverse {O : Type*} (tr : List (Event O)) :
    words tr.reverse=(words tr).reverse := by
  induction tr with
  | nil => rfl
  | cons e tr ih =>
    rw [List.reverse_cons,words_append,ih]
    cases e <;> simp

theorem degree_clean_snapshot_no_conflict {O C : Type*}
    (A : Spec O C) (tr : List (Event O)) (S : Snapshot A tr.reverse) :
    NoConflict A.kind (words tr) := by
  have ho : ∀ o∈words tr, A.pivot o∈S.state.data.ordinary ∧
      S.owners.owner (A.pivot o)=A.ownerCall o := by
    intro o hoo
    apply S.reads
    rwa [degree_words_reverse,List.mem_reverse]
  exact retained_reads_no_repeat A.toTapeView S.owners S.agreement (fun o _=>A.live o)
    (fun o _=>live_face_enabled_of_clean S.agreement S.triangleFree _ (A.live o))
    (fun o h=>(ho o h).1) (fun o h=>(ho o h).2)

variable {R I : Type*} {g : Graph} {os : List Offer} {L : ℕ}
local instance : DecidableEq Offer := Classical.decEq _

def degreePhysicalToken (i : I) :
    Event (Address R g os L)→(OfferType os)⊕(I×Address R g os L)
  | .read o=>.inl o.2
  | .enter o=>.inr (i,o)

theorem degree_clean_raw_tokens_nodup
    (i : I) (hi : ∀ T∈os,Eligible g T) (c : Call R g os L)
    (tr : List (Event (Op R g os L))) (hN : (tr.map CanonicalDefect.erase).Nodup)
    (S : Snapshot (spec hi (·=c)) tr.reverse) :
    ((tr.map CanonicalDefect.erase).map (degreePhysicalToken i)).Nodup := by
  classical
  have hC := degree_clean_snapshot_no_conflict (spec hi (·=c)) tr S
  apply List.Nodup.map_on _ hN
  intro e he f hf heq
  obtain ⟨e',he',rfl⟩:=List.mem_map.mp he
  obtain ⟨f',hf',rfl⟩:=List.mem_map.mp hf
  cases e' with
  | read o =>
    cases f' with
    | read p =>
      have ho : o∈words tr := words_of_read he'
      have hp : p∈words tr := words_of_read hf'
      have he : o.1.2=p.1.2 := Sum.inl.inj heq
      have hKind : (spec hi (·=c)).kind o=(spec hi (·=c)).kind p := congrArg Subtype.val he
      rw [hC o ho p hp hKind]
    | enter p =>
      change (Sum.inl o.1.2 : OfferType os ⊕ (I × Address R g os L)) = Sum.inr (i,p.1) at heq
      nomatch heq
  | enter o =>
    cases f' with
    | read p =>
      change (Sum.inr (i,o.1) : OfferType os ⊕ (I × Address R g os L)) = Sum.inl p.1.2 at heq
      nomatch heq
    | enter p =>
      have hEq : (i,o.1)=(i,p.1) := Sum.inr.inj heq
      exact congrArg Event.enter (congrArg Prod.snd hEq)

#print axioms degree_clean_raw_tokens_nodup
end
end JSP960.TerminalDegreeAdaptive
