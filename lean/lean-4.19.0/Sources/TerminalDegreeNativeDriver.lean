module

public import TerminalDegreeTagProgram
public import TerminalDegreeBoundedSkyPath
public import TerminalDegreeGridProjection
public import TerminalDegreeScoutRates
@[expose] public section

/-! Literal tagged scheduler. A valid history keeps every old physical
type, and synthetic keys of the next trial are still fresh. The size
bound is on actual completed/aborted eager logs, not expected work. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset CriticalQuery CriticalQuery.Predictable CriticalQuery.Reference
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookSingleSurvival Catalog Visits PriorCompetition SeedAndAncestors
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer} {L : ℕ}
local instance : DecidableEq (Address Unit g os L) := Classical.decEq _

abbrev DegreeDriverEvent (g : Graph) (os : List Offer) (L R : ℕ) :=
  Fin (R+1)×Event (Address Unit g os L)

abbrev DegreeDriverKey (g : Graph) (os : List Offer) (L R : ℕ) :=
  OfferType os⊕(Fin (R+1)×Address Unit g os L)

abbrev DegreeDriverRecord (g : Graph) (os : List Offer) (L R m : ℕ) :=
  DegreePacked (DegreeDriverEvent g os L R) (Fin (m+1)) Bool (DegreeDriverKey g os L R)

def degreeDriverKey {R : ℕ} (o : DegreeDriverEvent g os L R) : DegreeDriverKey g os L R :=
  degreePhysicalToken o.1 o.2

def degreeDriverIndex (R k : ℕ) : Fin (R+1) := ⟨min k R,by omega⟩

def degreeDriverRecordWords {R m : ℕ} (v : DegreeDriverRecord g os L R m) :
    List (OfferType os) :=
  (words (v.1.back.map (fun a=>a.1.2))).map (fun a=>a.2)

def degreeDriverHistoryKeys {A : Type*} {R m : ℕ}
    (h : List (A×DegreeDriverRecord g os L R m)) : Finset (DegreeDriverKey g os L R) := by
  classical
  exact (h.flatMap (fun q=>q.2.1.back.map (fun a=>degreeDriverKey a.1))).toFinset

def degreeDriverHistoryLabels {A : Type*} {R m : ℕ}
    (h : List (A×DegreeDriverRecord g os L R m)) : Finset ℕ :=
  degreeOldLabels (h.flatMap (fun q=>(degreeDriverRecordWords q.2).map Subtype.val))

def DegreeDriverGoodHistory {A : Type*} {R m : ℕ} (cap : ℕ)
    (h : List (A×DegreeDriverRecord g os L R m)) : Prop :=
  (∀ q∈h,(degreeDriverRecordWords q.2).length≤cap) ∧
    ∀ q∈h,∀ a∈q.2.1.back,a.1.1.val<h.length

theorem degree_driver_history_label_cap {A : Type*} {R m : ℕ} (cap : ℕ)
    (h : List (A×DegreeDriverRecord g os L R m))
    (hg : DegreeDriverGoodHistory cap h) (hR : h.length≤R) :
    (degreeDriverHistoryLabels h).card≤3*R*cap := by
  unfold degreeDriverHistoryLabels
  refine (degree_old_labels_card _).trans ?_
  have h' := degree_read_batches_count (h.map (fun q=>(degreeDriverRecordWords q.2).map Subtype.val)) cap (by
    intro row hr
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hr
    simpa only [List.length_map] using hg.1 q hq)
  rw [←List.flatMap_def,List.length_map] at h'
  exact (Nat.mul_le_mul_left _ (h'.trans (Nat.mul_le_mul_right _ hR))).trans_eq (by ring)

theorem degree_driver_fresh_checkpoints {A : Type*} {R m : ℕ} (cap : ℕ)
    (h : List (A×DegreeDriverRecord g os L R m))
    (hg : DegreeDriverGoodHistory cap h) (hR : h.length≤R) (o : Address Unit g os L) :
    Sum.inr (degreeDriverIndex R h.length,o)∉degreeDriverHistoryKeys h := by
  classical
  intro hh
  obtain ⟨q,hq,hp⟩:=List.mem_flatMap.mp (List.mem_toFinset.mp hh)
  obtain ⟨x,hx,hEq⟩:=List.mem_map.mp hp
  have ht := hg.2 q hq x hx
  obtain ⟨⟨j,e⟩,y⟩:=x
  cases e with
  | read p => cases hEq
  | enter p =>
    have he := congrArg (fun w : Fin (R+1)×Address Unit g os L=>w.1.val) (Sum.inr.inj hEq)
    change j.val<h.length at ht
    change j.val=min h.length R at he
    rw [min_eq_left hR] at he
    omega

theorem degree_driver_seen_face {A : Type*} {R m : ℕ}
    (h : List (A×DegreeDriverRecord g os L R m)) (T : OfferType os)
    (hT : Sum.inl T∈degreeDriverHistoryKeys h) :
    faceVerts T.val⊆degreeDriverHistoryLabels h := by
  classical
  obtain ⟨q,hq,hp⟩:=List.mem_flatMap.mp (List.mem_toFinset.mp hT)
  obtain ⟨a,ha,hEq⟩:=List.mem_map.mp hp
  obtain ⟨⟨i,o⟩,y⟩:=a
  cases o with
  | enter a => cases hEq
  | read a =>
    have hA : a.2=T := Sum.inl.inj hEq
    apply degree_old_labels_contains_eager_type
    apply List.mem_flatMap.mpr
    refine ⟨q,hq,List.mem_map.mpr ⟨T,?_,rfl⟩⟩
    apply List.mem_map.mpr
    exact ⟨a,RegisteredSupport.words_of_read (List.mem_map.mpr ⟨_,ha,rfl⟩),hA⟩

theorem degree_driver_history_labels_bounded {A : Type*} {R m n : ℕ}
    (hRange : ∀ T∈os,∀ v∈faceVerts T,v<n)
    (h : List (A×DegreeDriverRecord g os L R m)) :
    ∀ v∈degreeDriverHistoryLabels h,v<n := by
  classical
  intro v hv
  obtain ⟨T,hT,hV⟩:=mem_biUnion.mp hv
  obtain ⟨q,hq,hm⟩:=List.mem_flatMap.mp (List.mem_toFinset.mp hT)
  obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hm
  exact hRange _ (List.mem_toFinset.mp t.2) _ hV

theorem degree_driver_key_history_map {A : Type*} {R m : ℕ}
    (h obs : List (A×DegreeDriverRecord g os L R m)) :
    degreeReadTrialKeys (fun _ _ v=>degreeObservedRecordKeys degreeDriverKey (degreeDropLogBound v)) h obs =
      degreeDriverHistoryKeys obs.reverse := by
  classical
  ext k
  induction obs generalizing h with
  | nil => simp [degreeReadTrialKeys,degreeDriverHistoryKeys]
  | cons q qs ih =>
    have hI := ih ((q.1,q.2)::h)
    simp only [degreeDriverHistoryKeys,List.mem_toFinset,degreeObservedRecordKeys,degreeDropLogBound] at hI
    simp only [degreeReadTrialKeys,mem_union,List.reverse_cons,degreeDriverHistoryKeys,
      List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_toFinset,
      List.mem_append,degreeObservedRecordKeys,degreeDropLogBound]
    rw [hI]
    exact or_comm

def degreeDriverProgram {A : Type*}
    {R m : ℕ} (live : A→Prop) [DecidablePred live]
    (c : A→Call Unit g os L) (fuel : ℕ)
    (h : List (A×DegreeDriverRecord g os L R m)) (a : A) :
    Program (DegreeDriverEvent g os L R) (Fin (m+1)) Bool :=
  if live a then degreeAdaptProgram (degreeDriverIndex R h.length) Fin.castSucc
    (degreePriorityScout (c a) fuel (Fin.last (m+1))) else .stop false

def degreeDriverRun {A : Type*}
    {R m : ℕ} (live : A→Prop) [DecidablePred live]
    (c : A→Call Unit g os L) (fuel J : ℕ)
    (h : List (A×DegreeDriverRecord g os L R m)) (a : A)
    (z : DegreeDriverKey g os L R→Fin (m+1)) : DegreeDriverRecord g os L R m :=
  degreePackedRecord degreeDriverKey degreeDriverKey (degreeTaggedCap J) z
    (degreeDriverProgram live c fuel h a) (degreeDriverHistoryKeys h)

theorem degree_driver_appends_valid {A : Type*} {R m : ℕ}
    (hw : ∀ a∈os.toFinset,Eligible g a) (live : A→Prop) [DecidablePred live]
    (c : A→Call Unit g os L) (fuel J M : ℕ)
    (hc : ∀ a,live a→Regular (physicalCall (c a)) ∧ fuel+(c a).history.back.length≤L+1)
    (hM : ∀ e : HostEdge g,((physicalCatalog g os.toFinset hw).offers e).card≤M)
    (h : List (A×DegreeDriverRecord g os L R m)) (a : A)
    (z : DegreeDriverKey g os L R→Fin (m+1))
    (hg : DegreeDriverGoodHistory ((J+1)*(2*M)) h) :
    DegreeDriverGoodHistory ((J+1)*(2*M)) ((a,degreeDriverRun live c fuel J h a z)::h) := by
  classical
  let r := degreeDriverRun live c fuel J h a z
  have hTag : ∀ o∈r.1.back,o.1.1=degreeDriverIndex R h.length := by
    intro o ho
    by_cases hL : live a
    · exact degree_adapted_read_tag _ _ _ _ _ _ _ _ _ o
        (by simpa only [r,degreeDriverRun,degreePackedRecord,degreeDriverProgram,ite_eq_left hL] using ho)
    · simp only [r,degreeDriverRun,degreePackedRecord,degreeDriverProgram,ite_eq_right hL,
        degreeLogEval,List.not_mem_nil] at ho
  have hCount : (degreeDriverRecordWords r).length≤(J+1)*(2*M) := by
    by_cases hL : live a
    · let j := degreeDriverIndex R h.length
      have he := degree_adapted_logged_record j Fin.castSucc
        (degreeDriverKey (os:=os) (g:=g) (L:=L) (R:=R)) degreeDriverKey z (degreeTaggedCap J)
        (degreePhysicalCapReject J) (degree_tagged_cap_natural J _ j) (degreeDriverHistoryKeys h) []
        (degreePriorityScout (c a) fuel (Fin.last (m+1)))
      have hB := degree_logged_real_reads_count hw j (c a) (hc a hL).1 fuel J M (hc a hL).2
        (Fin.last (m+1)) id (fun o=>Fin.castSucc (z (degreeDriverKey (j,o)))) (degreeDriverHistoryKeys h) hM
      have he' := congrArg (fun q=>q.1.map Prod.fst) he
      simp only [degreeStripTaggedRecord,List.map_map,Function.comp_def,List.map_nil] at he'
      unfold degreeDriverRecordWords
      rw [List.length_map]
      rw [show r.1.back.map (fun a=>a.1.2)=_ from (by
        simpa only [r,degreeDriverRun,degreePackedRecord,degreeDriverProgram,ite_eq_left hL] using he')]
      exact hB
    · simp [r,degreeDriverRun,degreePackedRecord,degreeDriverProgram,hL,degreeDriverRecordWords,degreeLogEval,words]
  constructor
  · intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact hCount
    · exact hg.1 q hq
  · intro q hq o ho
    rcases List.mem_cons.mp hq with rfl|hq
    · rw [hTag o ho]
      simp [degreeDriverIndex]
    · have hh := hg.2 q hq o ho
      simp only [List.length_cons]
      omega

#print axioms degree_driver_appends_valid
end
end JSP960.TerminalDegreeAdaptive
